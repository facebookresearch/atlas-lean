/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity
public import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Leaf
public import Mathlib.Data.Finset.Max

/-!
# Vertex integrity directly from adjacency

Peel an isolate or leaf, recurse, then put back its original label and edge. Label order
only breaks ties. A finite acyclic graph never gets stuck, so the caller need not choose
a search root or provide component packs, parent pointers, or an optimality certificate.
-/

public section

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity

open Finset SimpleGraph SimpleGraph.VertexIntegrity Forest

variable {α : Type*} [LinearOrder α] (G : SimpleGraph α) [DecidableRel G.Adj]

private def neighbors (S : Finset α) (v : α) := S.filter (G.Adj v)
private def leaves (S : Finset α) := S.filter fun v => (neighbors G S v).card ≤ 1
private def restore (S : Finset α) (x : α) (F : Forest α) : Forest α :=
  let N := neighbors G S x
  if h : N.Nonempty then hang (N.min' h) x F else .join F (.plant x .empty)

private def peel : ℕ → Finset α → Option (Forest α)
  | 0,S => if S = ∅ then some .empty else none
  | t+1,S =>
    if S = ∅ then some .empty else
    let L := leaves G S
    if h : L.Nonempty then
      let x := L.min' h
      (peel t (S.erase x)).map (restore G S x)
    else none

private def Model (S : Finset α) (F : Forest α) := F.Valid ∧ F.verts = S ∧
  ∀ a ∈ S, ∀ b ∈ S, F.graph.Adj a b ↔ G.Adj a b

private theorem restore_model {S : Finset α} {x : α} (mem : x ∈ S)
    (small : (neighbors G S x).card ≤ 1)
    {F : Forest α} (model : Model G (S.erase x) F) : Model G S (restore G S x F) := by
  obtain ⟨ok,carrier,adj⟩ := model
  have fresh : x ∉ F.verts := by simp [carrier]
  have old {a b} (e : F.graph.Adj a b) : G.Adj a b := by
    obtain ⟨ma,mb⟩ := F.endpoints e; rw [carrier] at ma mb; exact (adj a ma b mb).mp e
  have kept {a b} (ma : a ∈ S) (mb : b ∈ S) (na : a ≠ x) (nb : b ≠ x) (e : G.Adj a b) :
      F.graph.Adj a b := (adj _ (mem_erase.mpr ⟨na,ma⟩) _ (mem_erase.mpr ⟨nb,mb⟩)).mpr e
  unfold restore; dsimp only; split
  next full =>
    let p := (neighbors G S x).min' full
    have pm : p ∈ neighbors G S x := min'_mem ..
    obtain ⟨ps,px⟩ := mem_filter.mp pm
    have only {a} (m : a ∈ S) (edge : G.Adj x a) : a = p :=
      card_le_one.mp small a (mem_filter.mpr ⟨m,edge⟩) p pm
    obtain ⟨valid,vs,_,edges⟩ := hang_spec ok (p := p) (v := x)
      (carrier ▸ mem_erase.mpr ⟨px.ne.symm,ps⟩) fresh
    refine ⟨valid,vs.trans (by rw [carrier,insert_erase mem]),?_⟩
    intro a ma b mb; rw [edges, sup_adj, SimpleGraph.edge_adj]; constructor
    · rintro (e | ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩)
      · exact old e
      · exact px.symm
      · exact px
    · intro e; by_cases ax : a = x
      · subst a; exact Or.inr ⟨Or.inr ⟨rfl, only mb e⟩, e.ne⟩
      by_cases bx : b = x
      · subst b; exact Or.inr ⟨Or.inl ⟨only ma e.symm, rfl⟩, e.ne⟩
      exact Or.inl (kept ma mb ax bx e)
  next empty =>
    have isolated {a} (m : a ∈ S) : ¬ G.Adj x a := fun edge => empty ⟨a,mem_filter.mpr ⟨m,edge⟩⟩
    refine ⟨by simp [Valid,verts,ok,fresh],by simp [verts,carrier,mem],?_⟩
    intro a ma b mb; have edges : (F.join (.plant x .empty)).graph.Adj a b ↔ F.graph.Adj a b := by
      simp [graph,roots]
    rw [edges]; exact ⟨old,fun e => kept ma mb (fun h => isolated mb (h ▸ e))
      (fun h => isolated ma (h ▸ e.symm)) e⟩

private theorem peel_sound {fuel S F} (h : peel G fuel S = some F) : Model G S F := by
  have empty : Model G (∅ : Finset α) .empty := by simp [Model,Valid,verts]
  induction fuel generalizing S F with
  | zero => rw [peel] at h; split at h <;> simp_all
  | succ fuel ih =>
    rw [peel] at h; split at h
    next eq => simp_all
    next _ =>
      dsimp only at h; split at h
      next found =>
        obtain ⟨U,ok,eq⟩ := Option.map_eq_some_iff.mp h; subst F
        have m := Finset.min'_mem (leaves G S) found
        obtain ⟨mem,small⟩ := mem_filter.mp m; exact restore_model G mem small (ih ok)
      next _ => cases h

private theorem total (ac : G.IsAcyclic) (fuel) (S : Finset α) (bound : S.card ≤ fuel) :
    ∃ F, peel G fuel S = some F := by
  induction fuel generalizing S with
  | zero => have eq : S = ∅ := card_eq_zero.mp (by omega); simp [peel,eq]
  | succ fuel ih =>
    by_cases empty : S = ∅
    · simp [peel,empty]
    · obtain ⟨x,m,small⟩ := exists_peelable G S ac (nonempty_iff_ne_empty.mpr empty)
      have full : (leaves G S).Nonempty := ⟨x,mem_filter.mpr ⟨m,small⟩⟩
      have rm := (mem_filter.mp (min'_mem (leaves G S) full)).1
      obtain ⟨F,ok⟩ := ih (S.erase ((leaves G S).min' full)) (by rw [card_erase_of_mem rm]; omega)
      simp [peel,empty,full,ok]

/-- **Build a decomposition from original adjacency.** Ties among leaves are broken
by label order. Finite acyclic input always succeeds; a return of `none` means that
peeling got stuck. No optimization is used in the construction.

Source: leaf-peeling adapter given here for the unweighted tree problem in Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
def decompose (V : Finset α) : Option (Forest α) := peel G V.card V

/-- **Successful peeling preserves adjacency in both directions.** The result is valid,
covers exactly the supplied labels, and preserves adjacency between pairs of those labels.
Edges incident to a label outside the carrier are not represented.

Source: proved here for the adjacency input to the vertex-integrity problem of Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem decompose_spec {V : Finset α} {F} (ok : decompose G V = some F) :
    F.Valid ∧ F.verts = V ∧ ∀ a ∈ V, ∀ b ∈ V, F.graph.Adj a b ↔ G.Adj a b := peel_sound G ok

/-- **Optimize vertex integrity given only the graph and finite carrier.** Return the
actual largest component size, optimal original deletion set and packing certificate.
The input is the induced graph on the supplied finite set: an ambient cycle outside this
carrier is not a reason for rejection. No rooted-tree structure need be supplied.

Source: constructed here for Drange et al., [§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2). -/
def fromGraph (V : Finset α) : Option (ℕ × Result α) := (decompose G V).map solve


/-- **A returned adjacency certificate is sound on the original graph.** Its deletion
attains the optimum, its reported cap is the true largest surviving order, and its
packing consists of disjoint sets connected inside the input graph itself. Soundness
requires only a successful return, not acyclicity outside the supplied vertex set.

Source: certificate proved here for the unweighted objective of Drange et al.,
[§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem fromGraph_sound {V : Finset α} {z : ℕ × Result α} (success : fromGraph G V = some z) :
    z.2.cut ⊆ V ∧ largest G (V \ z.2.cut) = z.1 ∧
    IsLeast {c | ∃ X ⊆ V, cost G V X = c} (z.2.cut.card + z.1) ∧
    z.2.pack.length = z.2.cut.card ∧ z.2.pack.Pairwise Disjoint ∧
    ∀ B ∈ z.2.pack, B ⊆ V ∧ z.1 < B.card ∧ ∃ r ∈ B, ∀ x ∈ B, Within G B r x := by
  obtain ⟨F,h,rfl⟩ := Option.map_eq_some_iff.mp success
  obtain ⟨vf,carrier,same⟩ := decompose_spec G h
  have leq (X : Finset α) : largest F.graph (V \ X) = largest G (V \ X) := largest_congr _
    (fun a ma b mb => same a (mem_sdiff.mp ma).1 b (mem_sdiff.mp mb).1)
  obtain ⟨run,sub,eq,best⟩ := solve_spec F vf; rw [carrier] at sub eq best
  obtain ⟨_,_,balance,sep,good⟩ := sweep_packing F vf (solve F).1
  rw [← run] at balance sep good; rw [carrier] at good
  refine ⟨sub,(leq _ ▸ eq),by simpa only [cost,leq] using best,balance,sep,?_⟩
  intro B m; obtain ⟨inside,big,r,root,conn⟩ := good B m
  refine ⟨inside,big,r,root,?_⟩; intro x hx
  obtain ⟨hr,hx',path⟩ := conn x hx
  have sameGraph : F.graph.induce (B : Set α) = G.induce (B : Set α) := by
    ext a b; exact same a (inside a.property) b (inside b.property)
  exact ⟨hr,hx',sameGraph ▸ path⟩

/-- **Every finite tree or forest is handled directly.** The adjacency solver returns
an attaining minimum over arbitrary original vertex subsets, with the largest order
measured using the actual connected components of the input graph after deletion.

Source: exact tree case proved here for the objective in Drange et al.,
[§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem fromGraph_spec (ac : G.IsAcyclic) (V : Finset α) : ∃ z, fromGraph G V = some z ∧
    z.2.cut ⊆ V ∧ largest G (V \ z.2.cut) = z.1 ∧
    IsLeast {c | ∃ X ⊆ V, cost G V X = c} (z.2.cut.card + z.1) := by
  obtain ⟨F,h⟩ := total G ac V.card V le_rfl; change decompose G V = some F at h
  have success : fromGraph G V = some (solve F) := by simp [fromGraph,h]
  obtain ⟨sub,eq,best,_⟩ := fromGraph_sound G success
  exact ⟨_,success,sub,eq,best⟩

end Cslib.Algorithms.Lean.TreeVertexIntegrity
