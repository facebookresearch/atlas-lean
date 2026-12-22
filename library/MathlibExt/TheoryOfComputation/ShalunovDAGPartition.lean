/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.ChainOfFn
import Mathlib.Order.Extension.Well

/-!
# Shalunov's low-degree DAG partition lemma

The theorem `MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartition.shalunov_dag_partition_wanted`
bounds the part size, in-degree and depth of an acyclic quotient after subdividing the edges
of a finite DAG.

Yakov Shalunov, "Improved Bounds on the Space Complexity of Circuit Evaluation",
CCC (2026), arXiv:2504.20950.
-/

@[expose] public section

namespace MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartition

/-- A subdivision replaces each edge by a nonempty directed path. Original vertices are
embedded injectively; path interiors are fresh and disjoint. Every vertex and edge of the
subdivision belongs to the original vertices or these replacement paths. This is a subdivision
predicate for loopless digraphs `G`: if `G` has a loop `u → u`, no `H` satisfies it, not even
`G` itself, since the replacement path of that loop starts and ends at the image of `u` and
must have no repeated vertex. -/
def IsSubdivision {s n : ℕ} (G : Digraph (Fin s)) (H : Digraph (Fin n)) : Prop :=
  ∃ ι : Fin s ↪ Fin n,
    ∃ interior : {e : Fin s × Fin s // G.Adj e.1 e.2} → List (Fin n),
      let path := fun e => ι e.val.1 :: (interior e ++ [ι e.val.2])
      (∀ e, (path e).Nodup ∧ (path e).IsChain H.Adj) ∧
      (∀ e, ∀ v ∈ interior e, ∀ u, v ≠ ι u) ∧
      (∀ e f, e ≠ f → List.Disjoint (interior e) (interior f)) ∧
      (∀ v, (∃ u, v = ι u) ∨ ∃ e, v ∈ interior e) ∧
      ∀ u v, H.Adj u v ↔ ∃ e, (u, v) ∈ (path e).zip (path e).tail

/-- The quotient has one vertex per nonempty part and edges between distinct parts
whenever an original edge crosses between them. Edges within a part are discarded. -/
def quotient {n : ℕ} (H : Digraph (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Digraph {A // A ∈ P.parts} where
  Adj A B := A ≠ B ∧ ∃ u ∈ A.val, ∃ v ∈ B.val, H.Adj u v

/-- A subdivision and partition with bounded part size and quotient in-degree.
The quotient is acyclic; its path lengths count edges, so a vertex list has length
`p.length - 1`. The predicate `depthBound` specifies the numerical bound. -/
def HasBoundedPartition {s : ℕ} (G : Digraph (Fin s)) (b inDegree : ℕ)
    (depthBound : ℕ → Prop) : Prop :=
  ∃ n : ℕ, ∃ H : Digraph (Fin n), IsSubdivision G H ∧
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)),
      (∀ A ∈ P.parts, A.card ≤ b) ∧
      WellFounded (quotient H P).Adj ∧
      (∀ A, ({B | (quotient H P).Adj B A} : Set _).ncard ≤ inDegree) ∧
      ∀ p : List {A // A ∈ P.parts},
        p.IsChain (quotient H P).Adj → p.Nodup → depthBound (p.length - 1)

private abbrev Edge {s : ℕ} (G : Digraph (Fin s)) :=
  {e : Fin s × Fin s // G.Adj e.1 e.2}

private abbrev src {s : ℕ} {G : Digraph (Fin s)} (e : Edge G) := e.val.1

private abbrev dst {s : ℕ} {G : Digraph (Fin s)} (e : Edge G) := e.val.2

-- Give the topological order its own type to keep the standard order on Fin.
private structure OrderedVertex (s : ℕ) where
  val : Fin s

private lemma exists_ordering {s : ℕ} (G : Digraph (Fin s)) (h : WellFounded G.Adj) :
    ∃ rank : Fin s ≃ Fin s, ∀ e : Edge G, rank (src e) < rank (dst e) := by
  let tag : Fin s ≃ OrderedVertex s :=
    ⟨OrderedVertex.mk, OrderedVertex.val, fun _ => rfl, fun ⟨_⟩ => rfl⟩
  let _ : Fintype (OrderedVertex s) := Fintype.ofEquiv (Fin s) tag
  let r (u v : OrderedVertex s) := G.Adj u.val v.val
  let _ : WellFounded r := InvImage.wf OrderedVertex.val h
  let order := WellFounded.wellOrderExtension r
  let _ : LinearOrder (OrderedVertex s) := order
  have hcard : Fintype.card (OrderedVertex s) = s :=
    (Fintype.card_congr tag).symm.trans (Fintype.card_fin s)
  let iso := Fintype.orderIsoFinOfCardEq (OrderedVertex s) hcard
  have hforward (e : Edge G) : order.lt (tag (src e)) (tag (dst e)) := by
    have he : r (tag (src e)) (tag (dst e)) := e.property
    exact Prod.Lex.left _ _ (WellFounded.rank_lt_of_rel he)
  exact ⟨tag.trans iso.symm.toEquiv, fun e => iso.symm.strictMono (hforward e)⟩

private lemma exists_edge_indices {s d : ℕ} (G : Digraph (Fin s))
    (h : ∀ v, ({u | G.Adj u v} : Set (Fin s)).ncard ≤ d) :
    ∃ index : Edge G → Fin d,
      ∀ e f, dst e = dst f → index e = index f → e = f := by
  classical
  let incoming (v : Fin s) : Set (Fin s) := {u | G.Adj u v}
  let _ (v : Fin s) : Fintype (incoming v) := Fintype.ofFinite _
  have hcard (v : Fin s) : Fintype.card (incoming v) ≤ d := by
    rw [Set.fintypeCard_eq_ncard]
    exact h v
  let slot (v : Fin s) : incoming v ↪ Fin d :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (hcard v))
  refine ⟨fun e => slot (dst e) ⟨src e, e.property⟩, ?_⟩
  rintro ⟨⟨u, v⟩, huv⟩ ⟨⟨u', v'⟩, huv'⟩ (rfl : v = v') he
  have he' := (slot v).injective he
  have hu : u = u' := congrArg Subtype.val he'
  subst u'
  rfl

-- An edge travels one level at a time. Its arrival level can precede
-- its target's level by one, in which case it enters the main part early.
private structure Routing {s : ℕ} (G : Digraph (Fin s)) (limit lanes : ℕ) where
  level : Fin s → ℕ
  level_le : ∀ v, level v ≤ limit
  forward : ∀ e : Edge G, level (src e) ≤ level (dst e)
  loopless : ∀ e : Edge G, src e ≠ dst e
  arrival : Edge G → ℕ
  arrival_le : ∀ e, arrival e ≤ level (dst e)
  target_le : ∀ e, level (dst e) ≤ arrival e + 1
  lane : Edge G → Fin lanes

namespace Routing

variable {s limit lanes : ℕ} {G : Digraph (Fin s)}

private abbrev Interior (D : Routing G limit lanes) :=
  {x : Edge G × Fin (limit + 1) // D.level (src x.1) < x.2.val ∧ x.2.val < D.level (dst x.1)}

private abbrev Vertex (D : Routing G limit lanes) := Fin s ⊕ D.Interior

-- A label records the level and, for a relay part, its arrival level and lane.
private abbrev Label (lanes : ℕ) := ℕ × Option (ℕ × Fin lanes)

private def label (D : Routing G limit lanes) : D.Vertex → Label lanes
  | .inl v => (D.level v, none)
  | .inr ⟨(e, j), _⟩ =>
      (j, if D.arrival e ≤ j.val then none else some (D.arrival e, D.lane e))

private def predLabel (B : Label lanes) (i : Option (Fin lanes)) : Label lanes :=
  (B.1 - 1, match i with
    | none => none
    | some k => B.2.or (some (B.1, k)))

private def span (D : Routing G limit lanes) (e : Edge G) := D.level (dst e) - (D.level (src e) + 1)

private def internal (D : Routing G limit lanes) (e : Edge G) (i : Fin (D.span e)) : D.Vertex :=
  .inr ⟨(e, ⟨D.level (src e) + (i.val + 1), by
    have := i.isLt
    have := D.level_le (dst e)
    unfold span at *
    omega⟩), by
    change D.level (src e) < D.level (src e) + (i.val + 1) ∧
      D.level (src e) + (i.val + 1) < D.level (dst e)
    have := i.isLt
    unfold span at *
    omega⟩

private def interior (D : Routing G limit lanes) (e : Edge G) : List D.Vertex :=
  List.ofFn (D.internal e)

private lemma mem_interior (D : Routing G limit lanes) (e : Edge G) (x : D.Vertex) :
    x ∈ D.interior e ↔ ∃ z : D.Interior, z.val.1 = e ∧ x = .inr z := by
  rw [interior, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨⟨f, j⟩, hj⟩, rfl, rfl⟩
    change D.level (src f) < j.val ∧ j.val < D.level (dst f) at hj
    have hi : j.val - (D.level (src f) + 1) < D.span f := by
      unfold span
      omega
    refine ⟨⟨j.val - (D.level (src f) + 1), hi⟩,
      congrArg Sum.inr (Subtype.ext (Prod.ext rfl (Fin.ext ?_)))⟩
    dsimp [internal]
    omega

private def path (D : Routing G limit lanes) (e : Edge G) : List D.Vertex :=
  .inl (src e) :: (D.interior e ++ [.inl (dst e)])

private lemma path_nodup (D : Routing G limit lanes) (e : Edge G) : (D.path e).Nodup := by
  rw [path, List.nodup_cons, List.nodup_append']
  refine ⟨?_, ?_, by simp, ?_⟩
  · simp [List.mem_append, D.mem_interior, D.loopless e]
  · apply List.nodup_ofFn_ofInjective
    intro i j h
    have he := congrArg (fun x => x.val.2.val) (Sum.inr.inj h)
    apply Fin.ext
    dsimp [internal] at he
    omega
  · intro x hx hlast
    simp only [List.mem_singleton] at hlast
    subst x
    simp [D.mem_interior] at hx

private def pathAt (D : Routing G limit lanes) (e : Edge G) (i : Fin (D.span e + 2)) : D.Vertex :=
  if i.val = 0 then .inl (src e)
  else if h : i.val - 1 < D.span e then D.internal e ⟨i.val - 1, h⟩
  else .inl (dst e)

private lemma path_eq_ofFn (D : Routing G limit lanes) (e : Edge G) :
    D.path e = List.ofFn (D.pathAt e) := by
  rw [List.ofFn_succ, List.ofFn_succ_last]
  simp [path, interior, pathAt, Fin.val_succ]

private def pathLevel (D : Routing G limit lanes) (e : Edge G) (i : ℕ) : ℕ :=
  min (D.level (src e) + i) (D.level (dst e))

private def edgeLabel (D : Routing G limit lanes) (e : Edge G) (j : ℕ) : Label lanes :=
  (j, if j = D.level (src e) ∨ D.arrival e ≤ j then none
      else some (D.arrival e, D.lane e))

private lemma label_pathAt (D : Routing G limit lanes) (e : Edge G) (i : Fin (D.span e + 2)) :
    D.label (D.pathAt e i) = D.edgeLabel e (D.pathLevel e i.val) := by
  have hforward := D.forward e
  have hi := i.isLt
  have hspan : D.span e = D.level (dst e) - (D.level (src e) + 1) := rfl
  by_cases h : i.val = 0
  · simp [pathAt, label, edgeLabel, pathLevel, h, min_eq_left hforward]
  by_cases h' : i.val - 1 < D.span e
  · have hlt : D.level (src e) + i.val < D.level (dst e) := by omega
    have hadd : i.val - 1 + 1 = i.val := by omega
    simp [pathAt, h, h', label, internal, hadd, pathLevel, edgeLabel, min_eq_left hlt.le]
  · have hle : D.level (dst e) ≤ D.level (src e) + i.val := by omega
    simp [pathAt, h, h', label, edgeLabel, pathLevel, min_eq_right hle, D.arrival_le e]

private lemma path_labels (D : Routing G limit lanes) (e : Edge G) : (D.path e).IsChain
    (fun x y => D.label x = D.label y ∨
      (D.label x).1 < (D.label y).1 ∧ ∃ i, D.label x = predLabel (D.label y) i) := by
  rw [D.path_eq_ofFn, List.isChain_ofFn]
  intro i hi
  simp only [D.label_pathAt]
  let j := D.pathLevel e i
  let j' := D.pathLevel e (i + 1)
  change D.edgeLabel e j = D.edgeLabel e j' ∨
    j < j' ∧ ∃ k, D.edgeLabel e j = predLabel (D.edgeLabel e j') k
  have hj : D.level (src e) ≤ j := by
    have := D.forward e
    dsimp [j, pathLevel]
    omega
  have hstep : j = j' ∨ j + 1 = j' := by
    dsimp [j, j', pathLevel]
    omega
  rcases hstep with heq | hstep
  · exact Or.inl (congrArg (D.edgeLabel e) heq)
  right
  refine ⟨by omega, ?_⟩
  have hp : j' - 1 = j := by omega
  by_cases hmain : j = D.level (src e) ∨ D.arrival e ≤ j
  · exact ⟨none, by simp [edgeLabel, predLabel, hmain, hp]⟩
  refine ⟨some (D.lane e), ?_⟩
  by_cases hnext : j' = D.level (src e) ∨ D.arrival e ≤ j'
  · have ha : D.arrival e = j' := by omega
    simp only [edgeLabel, ite_eq_right hmain, ite_eq_left hnext, predLabel, hp, Option.or]
    rw [ha]
  · simp [edgeLabel, predLabel, hmain, hnext, hp]

private lemma isChain_iff_zip {α : Type*} {r : α → α → Prop} {l : List α} :
    l.IsChain r ↔ ∀ p ∈ l.zip l.tail, r p.1 p.2 := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton => simp
  | cons_cons a b l _ ih =>
    simp [List.isChain_cons_cons, ih]

private lemma chain_length_le {α : Type*} (level : α → ℕ) (limit : ℕ)
    (hlevel : ∀ a, level a ≤ limit) (p : List α)
    (h : p.IsChain (fun a b => level a < level b)) : p.length - 1 ≤ limit := by
  have aux (a : α) (q : List α) (h : (a :: q).IsChain (fun x y => level x < level y)) :
      level a + q.length ≤ limit := by
    induction q generalizing a with
    | nil => simpa using hlevel a
    | cons b q ih =>
      obtain ⟨hab, hb⟩ := List.isChain_cons_cons.mp h
      have := ih b hb
      simp only [List.length_cons]
      omega
  cases p with
  | nil => simp
  | cons a q =>
    have := aux a q h
    simp only [List.length_cons]
    omega

private lemma hasBoundedPartition (D : Routing G limit lanes) {b : ℕ} {depth : ℕ → Prop}
    (place : D.Vertex → Fin b)
    (hplace : ∀ x y, D.label x = D.label y → place x = place y → x = y)
    (hdepth : ∀ j ≤ limit, depth j) : HasBoundedPartition G b (lanes + 1) depth := by
  classical
  let _ : Fintype D.Vertex := Fintype.ofFinite _
  let n := Fintype.card D.Vertex
  let index : D.Vertex ≃ Fin n := Fintype.equivFin _
  let embed : Fin s ↪ Fin n :=
    ⟨fun v => index (.inl v), fun _ _ h => Sum.inl.inj (index.injective h)⟩
  let interior (e : Edge G) := (D.interior e).map index
  let path (e : Edge G) := embed (src e) :: (interior e ++ [embed (dst e)])
  have path_eq (e : Edge G) : path e = (D.path e).map index := by
    change index (.inl (src e)) :: ((D.interior e).map index ++ [index (.inl (dst e))]) = _
    simp [Routing.path]
  let H : Digraph (Fin n) := ⟨fun u v => ∃ e, (u, v) ∈ (path e).zip (path e).tail⟩
  refine ⟨n, H, ⟨embed, interior, ?_, ?_, ?_, ?_, fun _ _ => Iff.rfl⟩, ?_⟩
  · intro e
    refine ⟨?_, isChain_iff_zip.mpr (fun p hp => ⟨e, hp⟩)⟩
    change (path e).Nodup
    rw [path_eq]
    exact (D.path_nodup e).map index.injective
  · intro e v hv u he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    obtain ⟨z, _, rfl⟩ := (D.mem_interior e x).mp hx
    have hbad : (Sum.inr z : D.Vertex) = .inl u := index.injective he
    cases hbad
  · intro e f hef v he hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hf
    obtain ⟨z, hz, rfl⟩ := (D.mem_interior e x).mp hx
    obtain ⟨w, hw, rfl⟩ := (D.mem_interior f y).mp hy
    have hzw := Sum.inr.inj (index.injective hyx.symm)
    exact hef (hz.symm.trans ((congrArg (fun r => r.val.1) hzw).trans hw))
  · intro v
    obtain ⟨x, rfl⟩ := index.surjective v
    cases x with
    | inl u => exact Or.inl ⟨u, rfl⟩
    | inr z =>
      exact Or.inr ⟨z.val.1, List.mem_map.mpr ⟨_, (D.mem_interior _ _).mpr ⟨z, rfl, rfl⟩, rfl⟩⟩
  let lab (v : Fin n) := D.label (index.symm v)
  let P := Finpartition.ofSetoid (Setoid.ker lab)
  let Part := {A // A ∈ P.parts}
  have mem_part (A : Part) {v w : Fin n} (hv : v ∈ A.val) :
      w ∈ A.val ↔ lab v = lab w := by
    have h := P.part_eq_of_mem A.property hv
    rw [← h]
    exact Finpartition.mem_part_ofSetoid_iff_rel
  let rep (A : Part) := (P.nonempty_of_mem_parts A.property).choose
  have hrep (A : Part) : rep A ∈ A.val := (P.nonempty_of_mem_parts A.property).choose_spec
  let partLabel (A : Part) := lab (rep A)
  have hlab (A : Part) {v : Fin n} (hv : v ∈ A.val) : partLabel A = lab v :=
    (mem_part A (hrep A)).mp hv
  have hlabel_inj : Function.Injective partLabel := by
    intro A B h
    apply Subtype.ext
    exact P.eq_of_mem_parts A.property B.property (hrep A) ((mem_part B (hrep B)).mpr h.symm)
  have hcross {A B : Part} (h : (quotient H P).Adj A B) :
      (partLabel A).1 < (partLabel B).1 ∧
        ∃ i, partLabel A = predLabel (partLabel B) i := by
    obtain ⟨hne, u, hu, v, hv, e, he⟩ := h
    have hc : (path e).IsChain (fun x y => lab x = lab y ∨
        (lab x).1 < (lab y).1 ∧ ∃ i, lab x = predLabel (lab y) i) := by
      rw [path_eq]
      apply List.isChain_map_of_isChain index (fun _ _ hab => ?_) (D.path_labels e)
      simpa [lab] using hab
    rw [hlab A hu, hlab B hv]
    exact ((isChain_iff_zip.mp hc) _ he).resolve_left fun heq =>
      hne (hlabel_inj ((hlab A hu).trans (heq.trans (hlab B hv).symm)))
  refine ⟨P, ?_, (InvImage.wf (fun A : Part => (partLabel A).1) Nat.lt_wfRel.wf).mono
    (fun _ _ h => (hcross h).1), ?_, ?_⟩
  · intro A hA
    have hcard := Finset.card_le_card_of_injOn (fun v => place (index.symm v))
      (s := A) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      (fun x hx y hy he => index.symm.injective (hplace _ _
        ((hlab ⟨A, hA⟩ hx).symm.trans (hlab ⟨A, hA⟩ hy)) he))
    simpa using hcard
  · intro A
    let predecessors : Set Part := {B | (quotient H P).Adj B A}
    let _ : Fintype predecessors := Fintype.ofFinite _
    let choice (B : predecessors) := (hcross B.property).2.choose
    have choice_inj : Function.Injective choice := by
      intro B C he
      apply Subtype.ext
      apply hlabel_inj
      exact (hcross B.property).2.choose_spec.trans
        ((congrArg (predLabel (partLabel A)) he).trans (hcross C.property).2.choose_spec.symm)
    calc
      predecessors.ncard = Fintype.card predecessors := (Set.fintypeCard_eq_ncard predecessors).symm
      _ ≤ Fintype.card (Option (Fin lanes)) := Fintype.card_le_of_injective choice choice_inj
      _ = lanes + 1 := by simp
  · intro p hp _
    apply hdepth
    refine chain_length_le (fun A : Part => (partLabel A).1) limit ?_ p
      (hp.imp fun _ _ h => (hcross h).1)
    intro A
    change (D.label (index.symm (rep A))).1 ≤ limit
    cases index.symm (rep A) with
    | inl v => exact D.level_le v
    | inr z => exact Nat.le_of_lt_succ z.val.2.isLt

end Routing

private lemma eq_of_div_mod {x y b : ℕ} (hdiv : x / b = y / b) (hmod : x % b = y % b) :
    x = y := by
  calc
    x = x % b + b * (x / b) := (Nat.mod_add_div _ _).symm
    _ = y % b + b * (y / b) := by rw [hdiv, hmod]
    _ = y := Nat.mod_add_div _ _

private lemma slot_lt {d i j k : ℕ} (hk : k < d) (hij : i < j) :
    d * i + k < d * j := by
  have h := Nat.mul_le_mul_left d hij
  rw [Nat.mul_succ] at h
  omega

private lemma slot_inj {d i j a c : ℕ} (ha : a < d) (hc : c < d)
    (h : d * i + a = d * j + c) : i = j ∧ a = c := by
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := slot_lt ha hlt
      omega
    · have := slot_lt hc hlt
      omega
  subst j
  exact ⟨rfl, by omega⟩

private lemma Routing.internal_arrival {s limit lanes : ℕ} {G : Digraph (Fin s)}
    (D : Routing G limit lanes) (z : D.Interior) :
    ((D.label (.inr z)).2.elim (D.label (.inr z)).1 Prod.fst) = D.arrival z.val.1 := by
  rcases z with ⟨⟨e, j⟩, _, hj⟩
  change j.val < D.level (dst e) at hj
  by_cases ha : D.arrival e ≤ j.val
  · have ht := D.target_le e
    have he : j.val = D.arrival e := by omega
    simp [Routing.label, he]
  · simp [Routing.label, ha]

private lemma Routing.inr_eq {s limit lanes : ℕ} {G : Digraph (Fin s)}
    (D : Routing G limit lanes) {x y : D.Interior}
    (he : x.val.1 = y.val.1) (hl : D.label (.inr x) = D.label (.inr y)) :
    (Sum.inr x : D.Vertex) = .inr y :=
  congrArg Sum.inr (Subtype.ext (Prod.ext he (Fin.ext (congrArg Prod.fst hl))))

-- Each vertex reserves d consecutive slots and occupies its last slot.
-- An incoming edge uses its own slot, which can lie in the preceding block.
private lemma strict_partition {s d b : ℕ} {G : Digraph (Fin s)}
    (rank : Fin s ≃ Fin s) (hrank : ∀ e : Edge G, rank (src e) < rank (dst e))
    (index : Edge G → Fin d)
    (hindex : ∀ e f, dst e = dst f → index e = index f → e = f)
    (hd : 0 < d) (hb : 0 < b) (hdb : d ≤ b) (hs : 0 < s) :
    HasBoundedPartition G b 2 (fun ℓ => b * ℓ < d * s) := by
  let last (v : Fin s) := d * (rank v).val + (d - 1)
  let ticket (e : Edge G) := d * (rank (dst e)).val + (index e).val
  have hlast (v : Fin s) : last v < d * s := slot_lt (by omega) (rank v).isLt
  let D : Routing G ((d * s - 1) / b) 1 :=
    { level := fun v => last v / b
      level_le := fun v => Nat.div_le_div_right (Nat.le_sub_one_of_lt (hlast v))
      forward := fun e => Nat.div_le_div_right (by
        have h := slot_lt (d := d) (k := d - 1) (by omega) (hrank e)
        dsimp [last]
        omega)
      loopless := fun e he => (hrank e).ne (congrArg rank he)
      arrival := fun e => ticket e / b
      arrival_le := fun e => Nat.div_le_div_right (by
        have h := (index e).isLt
        dsimp [last, ticket]
        omega)
      target_le := fun e => by
        have ha : last (dst e) ≤ ticket e + b := by
          dsimp [last, ticket]
          omega
        have h := Nat.div_le_div_right (c := b) ha
        calc
          last (dst e) / b ≤ (ticket e + b) / b := h
          _ = ticket e / b + 1 := by
            simpa only [Nat.mul_one] using Nat.add_mul_div_left (ticket e) 1 hb
      lane := fun _ => 0 }
  let digit : D.Vertex → ℕ
    | .inl v => last v
    | .inr z => ticket z.val.1
  have digit_div (x : D.Vertex) :
      (D.label x).2.elim (D.label x).1 Prod.fst = digit x / b := by
    cases x with
    | inl v => rfl
    | inr z => exact D.internal_arrival z
  have hdigit {x y : D.Vertex} (hl : D.label x = D.label y) (hp : digit x % b = digit y % b) :
      digit x = digit y :=
    eq_of_div_mod ((digit_div x).symm.trans (hl ▸ digit_div y)) hp
  refine D.hasBoundedPartition (fun x => ⟨digit x % b, Nat.mod_lt _ hb⟩) ?_ ?_
  · intro x y hl hp
    have he := hdigit hl (congrArg Fin.val hp)
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hv := (slot_inj (by omega) (by omega) (d := d)
          (a := d - 1) (c := d - 1) he).1
        exact congrArg Sum.inl (rank.injective (Fin.ext hv))
      | inr y =>
        have hv := (slot_inj (by omega) (index y.val.1).isLt he).1
        have hx : x = dst y.val.1 := rank.injective (Fin.ext hv)
        have hl' : D.level x = y.val.2.val := congrArg Prod.fst hl
        rw [hx] at hl'
        exact (y.property.2.ne hl'.symm).elim
    | inr x =>
      cases y with
      | inl y =>
        have hv := (slot_inj (by omega) (index x.val.1).isLt he.symm).1
        have hy : y = dst x.val.1 := rank.injective (Fin.ext hv)
        have hl' : D.level y = x.val.2.val := congrArg Prod.fst hl.symm
        rw [hy] at hl'
        exact (x.property.2.ne hl'.symm).elim
      | inr y =>
        obtain ⟨hv, hi⟩ := slot_inj (index x.val.1).isLt (index y.val.1).isLt he
        exact D.inr_eq (hindex _ _ (rank.injective (Fin.ext hv)) (Fin.ext hi)) hl
  · intro j hj
    have hmul := Nat.mul_le_mul_left b hj
    have hdiv := Nat.mul_div_le (d * s - 1) b
    have hpos := Nat.mul_pos hd hs
    omega

-- Each lane handles one incoming edge index per vertex in a size-b block.
private lemma refined_partition {s d b : ℕ} {G : Digraph (Fin s)}
    (rank : Fin s ≃ Fin s) (hrank : ∀ e : Edge G, rank (src e) < rank (dst e))
    (index : Edge G → Fin d)
    (hindex : ∀ e f, dst e = dst f → index e = index f → e = f)
    (hb : 0 < b) :
    HasBoundedPartition G b (d + 1) (fun ℓ => b * ℓ ≤ s) := by
  let level (v : Fin s) := (rank v).val / b
  let D : Routing G (s / b) d :=
    { level := level
      level_le := fun v => Nat.div_le_div_right (rank v).isLt.le
      forward := fun e => Nat.div_le_div_right (hrank e).le
      loopless := fun e he => (hrank e).ne (congrArg rank he)
      arrival := fun e => level (dst e)
      arrival_le := fun _ => le_rfl
      target_le := fun _ => Nat.le_succ _
      lane := index }
  let target : D.Vertex → Fin s
    | .inl v => v
    | .inr z => dst z.val.1
  have label_inr (z : D.Interior) :
      D.label (.inr z) = (z.val.2.val, some (level (dst z.val.1), index z.val.1)) := by
    have hlt : z.val.2.val < level (dst z.val.1) := z.property.2
    change (_, if level (dst z.val.1) ≤ z.val.2.val then none
      else some (level (dst z.val.1), index z.val.1)) = _
    rw [ite_eq_right (not_le_of_gt hlt)]
  refine D.hasBoundedPartition (fun x => ⟨(rank (target x)).val % b, Nat.mod_lt _ hb⟩) ?_ ?_
  · intro x y he hp
    have hmod : (rank (target x)).val % b = (rank (target y)).val % b := congrArg Fin.val hp
    have htarget (h : level (target x) = level (target y)) : target x = target y :=
      rank.injective (Fin.ext (eq_of_div_mod h hmod))
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (htarget (congrArg Prod.fst he))
      | inr y =>
        rw [label_inr y] at he
        simp [Routing.label] at he
    | inr x =>
      cases y with
      | inl y =>
        rw [label_inr x] at he
        simp [Routing.label] at he
      | inr y =>
        have h := he
        rw [label_inr, label_inr] at h
        have hinfo := Option.some.inj (congrArg Prod.snd h)
        exact D.inr_eq (hindex _ _ (htarget (congrArg Prod.fst hinfo))
          (congrArg Prod.snd hinfo)) he
  · intro j hj
    exact (Nat.mul_le_mul_left b hj).trans (Nat.mul_div_le s b)

/-- **Shalunov's low-degree DAG partition lemma.** A finite DAG on `s` vertices with
maximum in-degree `d > 1` admits, for every integer `d ≤ b ≤ s`, a subdivision and
partition into parts of size at most `b` whose acyclic quotient has in-degree at most
`2` and every directed path has fewer than `d * s / b` edges. The refinement permits
in-degree at most `d + 1` and depth at most `s / b`.

Acyclicity is expressed by well-founded adjacency on a finite vertex type. Quotient
self-loops are discarded, and path length counts edges. Bounds are cross-multiplied
by positive `b` to avoid truncated natural-number division.

Source: Yakov Shalunov, "Improved Bounds on the Space Complexity of Circuit Evaluation",
CCC (2026), arXiv:2504.20950. -/
public theorem shalunov_dag_partition_wanted
    (s d b : ℕ) (G : Digraph (Fin s))
    (hdag : WellFounded G.Adj)
    (hdegree : (∀ v, ({u | G.Adj u v} : Set (Fin s)).ncard ≤ d) ∧
      ∃ v, ({u | G.Adj u v} : Set (Fin s)).ncard = d)
    (hd : 1 < d) (hdb : d ≤ b) (hbs : b ≤ s) :
    HasBoundedPartition G b 2 (fun ℓ => b * ℓ < d * s) ∧
      HasBoundedPartition G b (d + 1) (fun ℓ => b * ℓ ≤ s)
    := by
  obtain ⟨rank, hrank⟩ := exists_ordering G hdag
  obtain ⟨index, hindex⟩ := exists_edge_indices G hdegree.1
  have hp : 0 < d := by omega
  have hb : 0 < b := hp.trans_le hdb
  exact ⟨strict_partition rank hrank index hindex hp hb hdb (hb.trans_le hbs),
    refined_partition rank hrank index hindex hb⟩

end MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartition
