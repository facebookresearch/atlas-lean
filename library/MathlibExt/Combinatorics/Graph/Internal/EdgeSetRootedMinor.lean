/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Internal.LinkedBranchDecomposition
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.WellFoundedSet
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Preorder.Finite
import MathlibExt.Combinatorics.Graph.MengerVertex
import MathlibExt.Order.LabelledForestWellQuasiOrder

/-!
# Rooted minors of edge sets

An incidence function `inc : Ω → Finset V` gives every edge in `Ω` its finite set of ends in `V`;
an edge with one end is a loop. A finite set `F` of edges is a graph on the ends of its members,
rooted at its boundary: the vertices that also lie on an edge outside `F`.

## Main definitions

* `MetaMathlibExt.EdgeSet.boundary`: the boundary of a set of edges.
* `MetaMathlibExt.EdgeSet.IsModel`: branch sets of one set of edges in another.
* `MetaMathlibExt.EdgeSet.IsRootedMinor`: rooted minors, a preorder on the finite sets of edges.

## Main results

* `MetaMathlibExt.EdgeSet.isRootedMinor_of_linked`: if `D ⊆ F` have boundaries of the same size and
  no set between them has a smaller one, then `D` is a rooted minor of `F`.
* `MetaMathlibExt.EdgeSet.exists_isRootedMinor_of_isBranchDecomposition`: for an incidence function
  with a uniform bound on the number of ends per edge, finite sets of edges with
  branch-decompositions of bounded width are well-quasi-ordered by the rooted minor relation.

## References

* N. Robertson, P. D. Seymour, *Graph minors. IV. Tree-width and well-quasi-ordering*, J. Combin.
  Theory Ser. B 48 (1990) 227–254 (not read; unverified).
* J. F. Geelen, A. M. H. Gerards, G. Whittle, *Branch-width and well-quasi-ordering in matroids and
  graphs*, J. Combin. Theory Ser. B 84 (2002) 270–290 (not read; unverified).
-/

public section

namespace MetaMathlibExt.EdgeSet

open Relation

variable {V Ω : Type*} [DecidableEq V] (inc : Ω → Finset V)

/-- The vertices incident with at least one edge of `F`. -/
@[expose] def verts (F : Finset Ω) : Finset V :=
  F.biUnion inc

open scoped Classical in
/-- The vertices incident with both an edge of `F` and an edge outside `F`. -/
@[expose] noncomputable def boundary (F : Finset Ω) : Finset V :=
  {v ∈ verts inc F | ∃ ω ∉ F, v ∈ inc ω}

variable {inc} {F F' F'' : Finset Ω}

/-- Corollary of `Finset.mem_biUnion`: the vertices of `F` are exactly the ends of its edges. -/
theorem mem_verts {v : V} : v ∈ verts inc F ↔ ∃ ω ∈ F, v ∈ inc ω :=
  Finset.mem_biUnion

/-- A boundary vertex lies on edges both inside and outside `F`, and conversely. -/
theorem mem_boundary {v : V} :
    v ∈ boundary inc F ↔ (∃ ω ∈ F, v ∈ inc ω) ∧ ∃ ω ∉ F, v ∈ inc ω := by
  simp [boundary, mem_verts]

/-- Corollary of `Finset.biUnion_subset_biUnion_of_subset_left`: `verts inc` is monotone. -/
theorem verts_mono (h : F ⊆ F') : verts inc F ⊆ verts inc F' :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

open scoped Classical in
/-- Corollary of `Finset.filter_subset`: every boundary vertex of `F` is a vertex of `F`. -/
theorem boundary_subset_verts (F : Finset Ω) : boundary inc F ⊆ verts inc F :=
  Finset.filter_subset _ _

private theorem mem_boundary_of_disjoint {L R : Finset Ω} (hd : Disjoint L R) {v : V}
    (hL : v ∈ verts inc L) (hR : v ∈ verts inc R) : v ∈ boundary inc L := by
  obtain ⟨ω, hω, h⟩ := mem_verts.mp hR
  exact mem_boundary.mpr
    ⟨mem_verts.mp hL, ω, fun h' ↦ Finset.disjoint_left.mp hd h' hω, h⟩

/- The number of boundary vertices is a connectivity function. -/
private theorem isConnectivity_card_boundary [DecidableEq Ω] :
    BranchTree.IsConnectivity fun F ↦ (boundary inc F).card where
  empty := by simp [boundary, verts]
  submodular A B := by
    rw [← Finset.card_union_add_card_inter (boundary inc (A ∩ B)),
      ← Finset.card_union_add_card_inter (boundary inc A)]
    refine Nat.add_le_add (Finset.card_le_card fun v ↦ ?_) (Finset.card_le_card fun v ↦ ?_) <;>
      simp only [Finset.mem_union, Finset.mem_inter, mem_boundary] <;> grind
  posimodular A B := by
    rw [← Finset.card_union_add_card_inter (boundary inc (A \ B)),
      ← Finset.card_union_add_card_inter (boundary inc A)]
    refine Nat.add_le_add (Finset.card_le_card fun v ↦ ?_) (Finset.card_le_card fun v ↦ ?_) <;>
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, mem_boundary] <;> grind

variable (inc)

/-- The vertices `a` and `b` lie in `S` and share an edge of `F`. -/
@[expose] def Link (F : Finset Ω) (S : Set V) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∃ ω ∈ F, a ∈ inc ω ∧ b ∈ inc ω

/-- Any two vertices of `S` are joined through edges of `F` without leaving `S`. -/
@[expose] def Joined (F : Finset Ω) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ReflTransGen (Link inc F S) a b

/- **Branch sets of a set of edges.** Sets `B v`, indexed by all vertices, are branch sets of the
finite set `F` of edges in the finite set `F'` of edges if

* `B v` is empty unless `v` lies on an edge in `F`, and consists of vertices on edges in `F'`;
* `B u` and `B v` are disjoint for `u ≠ v`;
* any two vertices of `B v` are joined by a sequence of vertices of `B v` in which consecutive
  vertices lie on a common edge in `F'`;
* for every edge in `F` there is an edge in `F'` that meets `B v` for each end `v` of the former. -/
/-- The sets `B v` form a branch-set model of `F` in `F'`. -/
structure IsModel (F F' : Finset Ω) (B : V → Set V) : Prop where
  /-- If `x ∈ B v`, then `v` is a vertex of `F` and `x` is a vertex of `F'`. -/
  verts_of_mem {v x : V} : x ∈ B v → v ∈ verts inc F ∧ x ∈ verts inc F'
  /-- Branch sets with different indices are disjoint. -/
  disjoint {u v x : V} : x ∈ B u → x ∈ B v → u = v
  /-- Any two vertices of `B v` are joined within `B v` by edges of `F'`. -/
  joined (v : V) : Joined inc F' (B v)
  /-- Each edge in `F` has an edge in `F'` meeting the branch sets of all its ends. -/
  exists_mem {ω : Ω} : ω ∈ F → ∃ ω' ∈ F', ∀ v ∈ inc ω, ∃ x ∈ inc ω', x ∈ B v

/- **Rooted minors.** A finite set `F` of edges is a rooted minor of a finite set `F'` of edges if
their boundaries have the same size and there are branch sets `B v` of `F` in `F'` such that `B v`
contains a boundary vertex of `F'` for every boundary vertex `v` of `F`. -/
/-- Some model of `F` in `F'` matches their equal-sized boundaries via its branch sets. -/
@[expose] def IsRootedMinor (F F' : Finset Ω) : Prop :=
  (boundary inc F).card = (boundary inc F').card ∧ ∃ B, IsModel inc F F' B ∧
    ∀ v ∈ boundary inc F, ∃ x ∈ boundary inc F', x ∈ B v

variable {inc}

omit [DecidableEq V] in
private theorem Link.symm {S : Set V} {a b : V} (h : Link inc F S a b) : Link inc F S b a := by
  obtain ⟨ha, hb, ω, hω, h1, h2⟩ := h
  exact ⟨hb, ha, ω, hω, h2, h1⟩

omit [DecidableEq V] in
private theorem reflTransGen_link_mono {S S' : Set V} (hF : F ⊆ F') (hS : S ⊆ S') {a b : V}
    (h : ReflTransGen (Link inc F S) a b) : ReflTransGen (Link inc F' S') a b :=
  ReflTransGen.mono (fun _ _ ⟨ha, hb, ω, hω, h⟩ ↦ ⟨hS ha, hS hb, ω, hF hω, h⟩) _ _ h

private theorem IsModel.refl (F : Finset Ω) :
    IsModel inc F F fun v ↦ {x | x = v ∧ v ∈ verts inc F} where
  verts_of_mem := by
    rintro v x ⟨rfl, h⟩
    exact ⟨h, h⟩
  disjoint := by
    rintro u v x ⟨rfl, -⟩ ⟨rfl, -⟩
    rfl
  joined := by
    rintro v a ⟨rfl, -⟩ b ⟨rfl, -⟩
    exact .refl
  exists_mem {ω} hω := ⟨ω, hω, fun v hv ↦ ⟨v, hv, rfl, mem_verts.mpr ⟨ω, hω, hv⟩⟩⟩

private theorem IsModel.trans {B C : V → Set V} (h : IsModel inc F F' B)
    (h' : IsModel inc F' F'' C) : IsModel inc F F'' fun v ↦ ⋃ x ∈ B v, C x where
  verts_of_mem := by
    simp only [Set.mem_iUnion]
    rintro v x ⟨y, hy, hx⟩
    exact ⟨(h.verts_of_mem hy).1, (h'.verts_of_mem hx).2⟩
  disjoint := by
    simp only [Set.mem_iUnion]
    rintro u v x ⟨y, hy, hx⟩ ⟨z, hz, hx'⟩
    obtain rfl := h'.disjoint hx hx'
    exact h.disjoint hy hz
  joined := by
    simp only [Joined, Set.mem_iUnion]
    rintro v a ⟨y, hy, ha⟩ b ⟨z, hz, hb⟩
    have hsub : ∀ {y}, y ∈ B v → C y ⊆ ⋃ x ∈ B v, C x := fun hy ↦
      Set.subset_biUnion_of_mem (u := C) hy
    have hyz := h.joined v y hy z hz
    clear hz
    induction hyz generalizing b with
    | refl => exact reflTransGen_link_mono subset_rfl (hsub hy) (h'.joined y a ha b hb)
    | @tail s t _ hst ih =>
      obtain ⟨hs, ht, ω, hω, hsω, htω⟩ := hst
      obtain ⟨ω', hω', hmem⟩ := h'.exists_mem hω
      obtain ⟨p, hpω, hp⟩ := hmem s hsω
      obtain ⟨q, hqω, hq⟩ := hmem t htω
      exact ((ih p hp).tail ⟨hsub hs hp, hsub ht hq, ω', hω', hpω, hqω⟩).trans
        (reflTransGen_link_mono subset_rfl (hsub ht) (h'.joined t q hq b hb))
  exists_mem {ω} hω := by
    obtain ⟨ω', hω', hmem⟩ := h.exists_mem hω
    obtain ⟨ω'', hω'', hmem'⟩ := h'.exists_mem hω'
    refine ⟨ω'', hω'', fun v hv ↦ ?_⟩
    obtain ⟨x, hx, hxv⟩ := hmem v hv
    obtain ⟨y, hy, hyx⟩ := hmem' x hx
    exact ⟨y, hy, Set.mem_biUnion hxv hyx⟩

private instance isPreorder_isRootedMinor : IsPreorder (Finset Ω) (IsRootedMinor inc) where
  refl F := ⟨rfl, _, .refl F, fun v hv ↦ ⟨v, hv, rfl, boundary_subset_verts _ hv⟩⟩
  trans := by
    rintro F F' F'' ⟨hc, B, hB, h⟩ ⟨hc', C, hC, h'⟩
    refine ⟨hc.trans hc', _, hB.trans hC, fun v hv ↦ ?_⟩
    obtain ⟨x, hx, hxv⟩ := h v hv
    obtain ⟨y, hy, hyx⟩ := h' x hx
    exact ⟨y, hy, Set.mem_biUnion hxv hyx⟩

/-! ### Labelled boundaries -/

/-- `F` is a rooted minor of `F'`, by branch sets that respect the labels of the boundary
vertices. -/
private def IsLabelledMinor (inc : Ω → Finset V) {ι : Type*} (F : Finset Ω) (ν : V → ι)
    (F' : Finset Ω) (ν' : V → ι) : Prop :=
  ∃ B, IsModel inc F F' B ∧
    (∀ v ∈ boundary inc F, ∃ x ∈ boundary inc F', x ∈ B v ∧ ν' x = ν v) ∧
    ∀ x ∈ boundary inc F', ∃ v ∈ boundary inc F, x ∈ B v ∧ ν' x = ν v

private theorem IsLabelledMinor.trans {ι : Type*} {ν ν' ν'' : V → ι}
    (h : IsLabelledMinor inc F ν F' ν') (h' : IsLabelledMinor inc F' ν' F'' ν'') :
    IsLabelledMinor inc F ν F'' ν'' := by
  obtain ⟨B, hB, h1, h2⟩ := h
  obtain ⟨C, hC, h1', h2'⟩ := h'
  refine ⟨_, hB.trans hC, fun v hv ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨x, hx, hxv, e⟩ := h1 v hv
    obtain ⟨y, hy, hyx, e'⟩ := h1' x hx
    exact ⟨y, hy, Set.mem_biUnion hxv hyx, e'.trans e⟩
  · obtain ⟨x, hx, hyx, e⟩ := h2' y hy
    obtain ⟨v, hv, hxv, e'⟩ := h2 x hx
    exact ⟨v, hv, Set.mem_biUnion hxv hyx, e.trans e'⟩

/-- Injective labels of the boundary can be carried along a rooted minor. -/
private theorem IsRootedMinor.exists_label (h : IsRootedMinor inc F F') {ι : Type*} {ν : V → ι}
    (hν : Set.InjOn ν (boundary inc F)) :
    ∃ ν' : V → ι, Set.InjOn ν' (boundary inc F') ∧ IsLabelledMinor inc F ν F' ν' := by
  obtain ⟨hc, B, hB, h⟩ := h
  choose! β hβ hβB using h
  have hinj : Set.InjOn β (boundary inc F) := fun u hu v hv huv ↦
    hB.disjoint (hβB u hu) (huv ▸ hβB v hv)
  have hsurj : ∀ x ∈ boundary inc F', ∃ v ∈ boundary inc F, β v = x :=
    Finset.surjOn_of_injOn_of_card_le β hβ hinj hc.ge
  choose! γ hγ hγβ using hsurj
  refine ⟨ν ∘ γ, fun x hx y hy hxy ↦ ?_, B, hB, fun v hv ↦ ⟨β v, hβ v hv, hβB v hv, ?_⟩,
    fun x hx ↦ ⟨γ x, hγ x hx, ?_, rfl⟩⟩
  · rw [← hγβ x hx, ← hγβ y hy, hν (hγ x hx) (hγ y hy) hxy]
  · exact congrArg ν (hinj (hγ _ (hβ v hv)) hv (hγβ _ (hβ v hv)))
  · have := hβB _ (hγ x hx)
    rwa [hγβ x hx] at this

omit [DecidableEq V] in
/-- An injective labelling of a small finite set of vertices. -/
private theorem exists_injOn_fin {n : ℕ} {s : Finset V} (hs : s.card ≤ n) :
    ∃ ν : V → Fin (n + 1), Set.InjOn ν s := by
  classical
  obtain ⟨e⟩ : Nonempty (s ↪ Fin (n + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs.trans n.le_succ)
  refine ⟨fun v ↦ if hv : v ∈ s then e ⟨v, hv⟩ else 0, fun u hu v hv huv ↦ ?_⟩
  simp only [Finset.mem_coe] at hu hv
  simp only [hu, hv, dite_true] at huv
  exact congrArg Subtype.val (e.injective huv)

/-- Along a sequence of rooted minors, the boundaries can be labelled compatibly. -/
private theorem exists_labels {c : ℕ → Finset Ω} (h : ∀ i, IsRootedMinor inc (c i) (c (i + 1)))
    {n : ℕ} (hn : (boundary inc (c 0)).card ≤ n) :
    ∃ ν : ℕ → V → Fin (n + 1), (∀ i, Set.InjOn (ν i) (boundary inc (c i))) ∧
      ∀ i j, i < j → IsLabelledMinor inc (c i) (ν i) (c j) (ν j) := by
  obtain ⟨ν₀, hν₀⟩ := exists_injOn_fin hn
  choose! next hnext hminor using fun i (ν : V → Fin (n + 1))
    (hν : Set.InjOn ν (boundary inc (c i))) ↦ (h i).exists_label hν
  let ν : ℕ → V → Fin (n + 1) := fun i ↦ Nat.rec ν₀ next i
  have hν : ∀ i, Set.InjOn (ν i) (boundary inc (c i)) := fun i ↦ by
    induction i with
    | zero => exact hν₀
    | succ i ih => exact hnext i _ ih
  refine ⟨ν, hν, fun i j hij ↦ ?_⟩
  induction j, hij using Nat.le_induction with
  | base => exact hminor i _ (hν i)
  | succ j _ ih => exact ih.trans (hminor j _ (hν j))

/-- The way in which the labelled boundaries of `L` and `R` meet each other and the boundary of
`L ∪ R`. -/
private def gluingPattern [DecidableEq Ω] (inc : Ω → Finset V) {ι κ : Type*} (L R : Finset Ω)
    (ν : V → ι) (ξ : V → κ) : Set (ι × κ) × Set ι × Set κ :=
  ({p | ∃ v ∈ boundary inc L, v ∈ boundary inc R ∧ ν v = p.1 ∧ ξ v = p.2},
    {i | ∃ v ∈ boundary inc L, v ∈ boundary inc (L ∪ R) ∧ ν v = i},
    {k | ∃ v ∈ boundary inc R, v ∈ boundary inc (L ∪ R) ∧ ξ v = k})

/-- Labelled minors of disjoint sets of edges that are glued to each other in the same way combine
to a rooted minor. -/
private theorem IsLabelledMinor.union [DecidableEq Ω] {ι κ : Type*} {L R L' R' : Finset Ω}
    {ν ν' : V → ι} {ξ ξ' : V → κ} (hd : Disjoint L R) (hd' : Disjoint L' R')
    (hν : Set.InjOn ν (boundary inc L)) (hξ : Set.InjOn ξ (boundary inc R))
    (hν' : Set.InjOn ν' (boundary inc L')) (hξ' : Set.InjOn ξ' (boundary inc R'))
    (hL : IsLabelledMinor inc L ν L' ν') (hR : IsLabelledMinor inc R ξ R' ξ')
    (hp : gluingPattern inc L R ν ξ = gluingPattern inc L' R' ν' ξ')
    (hc : (boundary inc (L ∪ R)).card = (boundary inc (L' ∪ R')).card) :
    IsRootedMinor inc (L ∪ R) (L' ∪ R') := by
  obtain ⟨B, hB, hB1, hB2⟩ := hL
  obtain ⟨C, hC, hC1, hC2⟩ := hR
  simp only [gluingPattern, Prod.mk.injEq, Set.ext_iff, Set.mem_ofPred_eq, Prod.forall] at hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  -- A vertex in branch sets for both sides is a boundary vertex, so these belong to one vertex.
  have key : ∀ {u v x}, x ∈ B u → x ∈ C v → u = v := fun {u v x} hu hv ↦ by
    have hxL := mem_boundary_of_disjoint hd' (hB.verts_of_mem hu).2 (hC.verts_of_mem hv).2
    have hxR := mem_boundary_of_disjoint hd'.symm (hC.verts_of_mem hv).2 (hB.verts_of_mem hu).2
    obtain ⟨u', hu', hxu', e⟩ := hB2 x hxL
    obtain ⟨v', hv', hxv', e'⟩ := hC2 x hxR
    obtain ⟨y, hyL, hyR, h1, h2⟩ := (hp1 _ _).mpr ⟨x, hxL, hxR, rfl, rfl⟩
    rw [hB.disjoint hu hxu', hC.disjoint hv hxv', ← hν hyL hu' (h1.trans e),
      ← hξ hyR hv' (h2.trans e')]
  -- If the branch sets of `v` on both sides are nonempty, they share a vertex.
  have share : ∀ {v x y}, x ∈ B v → y ∈ C v → ∃ z, z ∈ B v ∧ z ∈ C v := fun {v x y} hx hy ↦ by
    have hvL := mem_boundary_of_disjoint hd (hB.verts_of_mem hx).1 (hC.verts_of_mem hy).1
    have hvR := mem_boundary_of_disjoint hd.symm (hC.verts_of_mem hy).1 (hB.verts_of_mem hx).1
    obtain ⟨z, hzL, hzR, h1, h2⟩ := (hp1 _ _).mp ⟨v, hvL, hvR, rfl, rfl⟩
    obtain ⟨x', hx', hxv, e⟩ := hB1 v hvL
    obtain ⟨y', hy', hyv, e'⟩ := hC1 v hvR
    rw [hν' hx' hzL (e.trans h1.symm)] at hxv
    rw [hξ' hy' hzR (e'.trans h2.symm)] at hyv
    exact ⟨z, hxv, hyv⟩
  refine ⟨hc, fun v ↦ B v ∪ C v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro v x (hx | hx)
    · exact (hB.verts_of_mem hx).imp (verts_mono Finset.subset_union_left ·)
        (verts_mono Finset.subset_union_left ·)
    · exact (hC.verts_of_mem hx).imp (verts_mono Finset.subset_union_right ·)
        (verts_mono Finset.subset_union_right ·)
  · rintro u v x (hu | hu) (hv | hv)
    exacts [hB.disjoint hu hv, key hu hv, (key hv hu).symm, hC.disjoint hu hv]
  · intro v
    have hl : ∀ a ∈ B v, ∀ b ∈ B v,
        ReflTransGen (Link inc (L' ∪ R') (B v ∪ C v)) a b := fun a ha b hb ↦
      reflTransGen_link_mono Finset.subset_union_left Set.subset_union_left
        (hB.joined v a ha b hb)
    have hr : ∀ a ∈ C v, ∀ b ∈ C v,
        ReflTransGen (Link inc (L' ∪ R') (B v ∪ C v)) a b := fun a ha b hb ↦
      reflTransGen_link_mono Finset.subset_union_right Set.subset_union_right
        (hC.joined v a ha b hb)
    rintro a (ha | ha) b (hb | hb)
    · exact hl a ha b hb
    · obtain ⟨z, hzB, hzC⟩ := share ha hb
      exact (hl a ha z hzB).trans (hr z hzC b hb)
    · obtain ⟨z, hzB, hzC⟩ := share hb ha
      exact (hr a ha z hzC).trans (hl z hzB b hb)
    · exact hr a ha b hb
  · intro ω hω
    rcases Finset.mem_union.mp hω with hω | hω
    · obtain ⟨ω', hω', h⟩ := hB.exists_mem hω
      exact ⟨ω', Finset.mem_union_left _ hω', fun v hv ↦
        (h v hv).imp fun _ ↦ And.imp_right Or.inl⟩
    · obtain ⟨ω', hω', h⟩ := hC.exists_mem hω
      exact ⟨ω', Finset.mem_union_right _ hω', fun v hv ↦
        (h v hv).imp fun _ ↦ And.imp_right Or.inr⟩
  · intro v hv
    obtain ⟨⟨ω, hω, hvω⟩, ω', hω', hvω'⟩ := mem_boundary.mp hv
    rw [Finset.mem_union, not_or] at hω'
    rcases Finset.mem_union.mp hω with hω | hω
    · have hvL : v ∈ boundary inc L := mem_boundary.mpr ⟨⟨ω, hω, hvω⟩, ω', hω'.1, hvω'⟩
      obtain ⟨z, hzL, hz, h1⟩ := (hp2 _).mp ⟨v, hvL, hv, rfl⟩
      obtain ⟨x, hx, hxv, e⟩ := hB1 v hvL
      exact ⟨z, hz, .inl (hν' hx hzL (e.trans h1.symm) ▸ hxv)⟩
    · have hvR : v ∈ boundary inc R := mem_boundary.mpr ⟨⟨ω, hω, hvω⟩, ω', hω'.2, hvω'⟩
      obtain ⟨z, hzR, hz, h1⟩ := (hp3 _).mp ⟨v, hvR, hv, rfl⟩
      obtain ⟨x, hx, hxv, e⟩ := hC1 v hvR
      exact ⟨z, hz, .inr (hξ' hx hzR (e.trans h1.symm) ▸ hxv)⟩

/-- If `L i` and `R i` are disjoint for all `i`, and both sequences ascend in the rooted minor
relation, then so do two terms of the sequence `L i ∪ R i`. -/
private theorem exists_isRootedMinor_union [DecidableEq Ω] {L R : ℕ → Finset Ω}
    (hd : ∀ i, Disjoint (L i) (R i)) (hL : ∀ i, IsRootedMinor inc (L i) (L (i + 1)))
    (hR : ∀ i, IsRootedMinor inc (R i) (R (i + 1))) :
    ∃ i j, i < j ∧ IsRootedMinor inc (L i ∪ R i) (L j ∪ R j) := by
  obtain ⟨ν, hν, hνL⟩ := exists_labels hL le_rfl
  obtain ⟨ξ, hξ, hξR⟩ := exists_labels hR le_rfl
  have hcard : ∀ i, (boundary inc (L i ∪ R i)).card ≤
      (boundary inc (L 0)).card + (boundary inc (R 0)).card := fun i ↦ by
    have hle : (boundary inc (L i ∪ R i)).card ≤
        (boundary inc (L i)).card + (boundary inc (R i)).card := by
      refine (Finset.card_le_card fun v ↦ ?_).trans (Finset.card_union_le _ _)
      simp only [Finset.mem_union, mem_boundary]
      grind
    refine hle.trans_eq ?_
    clear hle
    induction i with
    | zero => rfl
    | succ i ih => rw [← ih, (hL i).1, (hR i).1]
  obtain ⟨i, j, hij, h⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i ↦ (gluingPattern inc (L i) (R i) (ν i) (ξ i),
      Fin.mk (n := (boundary inc (L 0)).card + (boundary inc (R 0)).card + 1)
        (boundary inc (L i ∪ R i)).card (Nat.lt_succ_of_le (hcard i))))
    fun _ ↦ Set.mem_univ _
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  exact ⟨i, j, hij, (hνL i j hij).union (hd i) (hd j) (hν i) (hξ i) (hν j) (hξ j) (hξR i j hij)
    h.1 h.2⟩

/-! ### Single edges -/

/-- If every edge has at most `n` ends, then the sets of at most one edge are partially
well-ordered by the rooted minor relation. -/
private theorem partiallyWellOrderedOn_isRootedMinor_card_le_one {n : ℕ}
    (hn : ∀ ω, (inc ω).card ≤ n) :
    {F : Finset Ω | F.card ≤ 1}.PartiallyWellOrderedOn (IsRootedMinor inc) := by
  classical
  rw [Set.partiallyWellOrderedOn_iff_exists_lt]
  intro c hc
  have hcard : ∀ i, (verts inc (c i)).card ≤ n := fun i ↦
    (Finset.card_biUnion_le_card_mul _ _ n fun ω _ ↦ hn ω).trans
      ((Nat.mul_le_mul_right n (hc i)).trans_eq (one_mul n))
  choose ν hν using fun i ↦ exists_injOn_fin (hcard i)
  obtain ⟨i, j, hij, h⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i ↦ ((⟨(c i).card, Nat.lt_succ_of_le (hc i)⟩ : Fin 2),
      (verts inc (c i)).image (ν i), (boundary inc (c i)).image (ν i)))
    fun _ ↦ Set.mem_univ _
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hsub : ∀ {i v}, v ∈ boundary inc (c i) → v ∈ verts inc (c i) :=
    fun h ↦ boundary_subset_verts _ h
  refine ⟨i, j, hij, ?_, fun v ↦ {x | v ∈ verts inc (c i) ∧ x ∈ verts inc (c j) ∧
    ν j x = ν i v}, ⟨fun h ↦ ⟨h.1, h.2.1⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [← Finset.card_image_of_injOn ((hν i).mono fun _ ↦ hsub), h3,
      Finset.card_image_of_injOn ((hν j).mono fun _ ↦ hsub)]
  · rintro u v x ⟨hu, -, h⟩ ⟨hv, -, h'⟩
    exact hν i hu hv (h.symm.trans h')
  · rintro v a ⟨-, ha, h⟩ b ⟨-, hb, h'⟩
    rw [hν j ha hb (h.trans h'.symm)]
  · intro ω hω
    obtain ⟨ω', hω'⟩ : (c j).Nonempty := Finset.card_pos.mp (h1 ▸ Finset.card_pos.mpr ⟨ω, hω⟩)
    refine ⟨ω', hω', fun v hv ↦ ?_⟩
    have hv' := mem_verts.mpr ⟨ω, hω, hv⟩
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp (h2 ▸ Finset.mem_image_of_mem (ν i) hv')
    obtain ⟨ω'', hω'', hx'⟩ := mem_verts.mp hx
    rw [Finset.card_le_one.mp (hc j) _ hω'' _ hω'] at hx'
    exact ⟨x, hx', hv', hx, hxv⟩
  · intro v hv
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp (h3 ▸ Finset.mem_image_of_mem (ν i) hv)
    exact ⟨x, hx, hsub hv, hsub hx, hxv⟩

/-! ### Linked pairs -/

omit [DecidableEq V] in
private theorem joined_of_forall {S : Set V} {x : V}
    (h : ∀ b ∈ S, ReflTransGen (Link inc F S) x b) : Joined inc F S := fun a ha b hb ↦ by
  have : Std.Symm (Link inc F S) := ⟨fun _ _ h ↦ h.symm⟩
  exact (symm_of (ReflTransGen (Link inc F S)) (h a ha)).trans (h b hb)

/-- The graph of the edges in `E` on the vertices in `X`, with a new vertex `false` joined to `A`
and a new vertex `true` joined to `B`. -/
private def terminalGraph (inc : Ω → Finset V) (E : Finset Ω) (A B X : Finset V) :
    SimpleGraph (X ⊕ Bool) where
  Adj
    | .inl a, .inl b => a ≠ b ∧ ∃ ω ∈ E, a.1 ∈ inc ω ∧ b.1 ∈ inc ω
    | .inl a, .inr i => a.1 ∈ bif i then B else A
    | .inr i, .inl a => a.1 ∈ bif i then B else A
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | i) (b | j) h
    exacts [⟨h.1.symm, h.2.imp fun _ h ↦ ⟨h.1, h.2.2, h.2.1⟩⟩, h, h, h]⟩
  loopless := ⟨by
    rintro (a | i) h
    exacts [h.1 rfl, h]⟩

/-- The vertices of `X` on a walk. -/
private def walkVerts {E : Finset Ω} {A B X : Finset V} {u w : X ⊕ Bool}
    (q : (terminalGraph inc E A B X).Walk u w) : Set V :=
  {v | ∃ h : v ∈ X, .inl ⟨v, h⟩ ∈ q.support}

omit [DecidableEq V] in
/-- The vertices of `X` on a path to the new vertex `true` are joined through edges in `E`. -/
private theorem joined_walkVerts {E : Finset Ω} {A B X : Finset V} {u w : X ⊕ Bool}
    (q : (terminalGraph inc E A B X).Walk u w) (hw : w = .inr true) (hq : q.support.Nodup)
    (hs : .inr false ∉ q.support) {x : X} (hx : u = .inl x) :
    (∀ v ∈ walkVerts q, ReflTransGen (Link inc E (walkVerts q)) x v) ∧
      ∃ b ∈ B, b ∈ walkVerts q := by
  induction q generalizing x with
  | nil => simp [hw] at hx
  | @cons u u' w hadj q ih =>
    subst hx hw
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hq
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hs
    have hmem : ∀ {v}, v ∈ walkVerts (.cons hadj q) ↔ v = x ∨ v ∈ walkVerts q := by
      intro v
      simp only [walkVerts, Set.mem_ofPred_eq, SimpleGraph.Walk.support_cons, List.mem_cons,
        Sum.inl.injEq]
      constructor
      · rintro ⟨h, rfl | h'⟩
        exacts [.inl rfl, .inr ⟨h, h'⟩]
      · rintro (rfl | ⟨h, h'⟩)
        exacts [⟨x.2, .inl rfl⟩, ⟨h, .inr h'⟩]
    rcases u' with y | i
    · obtain ⟨h1, b, hb, hbq⟩ := ih rfl hq.2 hs.2 rfl
      have hsub : walkVerts q ⊆ walkVerts (.cons hadj q) := fun v hv ↦ hmem.mpr (.inr hv)
      have hy : y.1 ∈ walkVerts q := ⟨y.2, q.start_mem_support⟩
      refine ⟨fun v hv ↦ ?_, b, hb, hsub hbq⟩
      rcases hmem.mp hv with rfl | hv
      · exact .refl
      · exact .head ⟨hmem.mpr (.inl rfl), hsub hy, hadj.2⟩
          (reflTransGen_link_mono subset_rfl hsub (h1 v hv))
    · cases i with
      | false => exact absurd q.start_mem_support hs.2
      | true =>
        have hnil : q = .nil := (SimpleGraph.Walk.isPath_iff_nil.mp
          ((SimpleGraph.Walk.isPath_def q).mpr hq.2)).eq_nil
        have hempty : ∀ {v}, v ∉ walkVerts q := by
          rintro v ⟨h, h'⟩
          simp [hnil] at h'
        refine ⟨fun v hv ↦ ?_, x, hadj, hmem.mpr (.inl rfl)⟩
        rcases hmem.mp hv with rfl | hv
        exacts [.refl, absurd hv hempty]

/-- If at least `k` vertices are needed to separate `A` from `B` in the graph of the edges in `E`,
then there are `k` pairwise disjoint sets of vertices, each joined through edges in `E` and meeting
both `A` and `B`. -/
private theorem exists_disjoint_joined {E : Finset Ω} {A B : Finset V} {k : ℕ}
    (h : ∀ S R : Finset V, A ⊆ S ∪ R → Disjoint R B →
      (∀ ω ∈ E, ∀ a ∈ inc ω, ∀ b ∈ inc ω, a ∈ R → b ∈ S ∪ R) → k ≤ S.card) :
    ∃ T : Fin k → Set V, (∀ i j x, x ∈ T i → x ∈ T j → i = j) ∧
      ∀ i, Joined inc E (T i) ∧ (∃ a ∈ A, a ∈ T i) ∧ ∃ b ∈ B, b ∈ T i := by
  classical
  let X : Finset V := A ∪ B ∪ verts inc E
  have hAX : A ⊆ X := Finset.subset_union_left.trans Finset.subset_union_left
  let H := terminalGraph inc E A B X
  obtain ⟨n, ⟨C, hCn, hsC, htC, hC, -⟩, P, hP, hdisj, -⟩ :=
    menger_vertex H (.inr false) (.inr true) (by simp) (fun h ↦ h)
  -- The separator `C` gives a separating pair `S`, `R` of sets of vertices.
  let S : Finset V := C.toLeft.image Subtype.val
  have hS : ∀ {v} (hv : v ∈ X), .inl ⟨v, hv⟩ ∈ C → v ∈ S := fun hv hvC ↦
    Finset.mem_image.mpr ⟨⟨_, hv⟩, Finset.mem_toLeft.mpr hvC, rfl⟩
  let R : Finset V := {v ∈ X | ∃ (hv : v ∈ X) (p : H.Walk (.inr false) (.inl ⟨v, hv⟩)),
    ∀ y ∈ p.support, y ∉ C}
  have hk : k ≤ n := by
    refine (h S R (fun a ha ↦ ?_) (Finset.disjoint_left.mpr fun b hbR hb ↦ ?_)
      (fun ω hω a ha b hb haR ↦ ?_)).trans
      ((Finset.card_image_le.trans Finset.card_toLeft_le).trans hCn.le)
    · by_cases haC : .inl ⟨a, hAX ha⟩ ∈ C
      · exact Finset.mem_union_left _ (hS _ haC)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hAX ha, hAX ha,
          .cons (show H.Adj (.inr false) (.inl ⟨a, hAX ha⟩) from ha) .nil, ?_⟩)
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hsC, haC⟩
    · obtain ⟨-, hbX, p, hp⟩ := Finset.mem_filter.mp hbR
      obtain ⟨y, hy, hyC⟩ := hC (p.concat (show H.Adj (.inl ⟨b, hbX⟩) (.inr true) from hb))
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      exacts [hp y hy hyC, htC hyC]
    · obtain ⟨-, haX, p, hp⟩ := Finset.mem_filter.mp haR
      have hbX : b ∈ X := Finset.mem_union_right _ (mem_verts.mpr ⟨ω, hω, hb⟩)
      by_cases hab : a = b
      · exact Finset.mem_union_right _ (hab ▸ haR)
      by_cases hbC : .inl ⟨b, hbX⟩ ∈ C
      · exact Finset.mem_union_left _ (hS _ hbC)
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbX, hbX,
        p.concat (show H.Adj (.inl ⟨a, haX⟩) (.inl ⟨b, hbX⟩) from
          ⟨fun h ↦ hab (congrArg Subtype.val h), ω, hω, ha, hb⟩), fun y hy ↦ ?_⟩)
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      exacts [hp y hy, hbC]
  refine ⟨fun i ↦ walkVerts (P (Fin.castLE hk i)), fun i j x ⟨hx, hi⟩ ⟨_, hj⟩ ↦ ?_, fun i ↦ ?_⟩
  · by_contra hij
    simpa using hdisj _ _ (fun h ↦ hij (Fin.castLE_injective hk h)) _ hi hj
  · have hnodup := hP (Fin.castLE hk i)
    obtain ⟨u, hadj, q, hq⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne (by simp) (P (Fin.castLE hk i))
    rw [hq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    have hverts : walkVerts (P (Fin.castLE hk i)) = walkVerts q := by
      ext v
      simp [walkVerts, hq]
    rcases u with x | j
    · obtain ⟨h1, h2⟩ := joined_walkVerts q rfl hnodup.2 hnodup.1 rfl
      simp only [hverts]
      exact ⟨joined_of_forall h1, ⟨x, hadj, x.2, q.start_mem_support⟩, h2⟩
    · exact hadj.elim

/- **Linked pairs are rooted minors.** Let `D ⊆ F` be finite sets of edges whose boundaries have
the same number of vertices, and suppose that no set `A` of edges with `D ⊆ A ⊆ F` has a boundary
with fewer vertices. Then `D` is a rooted minor of `F`. -/
/-- If `D ⊆ F` both minimise boundary size on `[D, F]`, then `D` is a rooted minor of `F`. -/
theorem isRootedMinor_of_linked {D F : Finset Ω} (hDF : D ⊆ F)
    (hc : (boundary inc D).card = (boundary inc F).card)
    (h : ∀ A, D ⊆ A → A ⊆ F → (boundary inc D).card ≤ (boundary inc A).card) :
    IsRootedMinor inc D F := by
  classical
  obtain ⟨T, hT, hTj⟩ := exists_disjoint_joined (inc := inc) (E := F \ D)
    (A := boundary inc D) (B := boundary inc F) (k := (boundary inc D).card)
    fun S R hAS hRB hR ↦ by
    let A := D ∪ {ω ∈ F \ D | ∃ a ∈ inc ω, a ∈ R}
    have hAF : A ⊆ F := Finset.union_subset hDF
      ((Finset.filter_subset ..).trans Finset.sdiff_subset)
    refine (h A Finset.subset_union_left hAF).trans (Finset.card_le_card fun v hv ↦ ?_)
    obtain ⟨⟨ω, hω, hvω⟩, ω', hω', hvω'⟩ := mem_boundary.mp hv
    by_contra hvS
    have hvR : v ∈ R := by
      rcases Finset.mem_union.mp hω with hωD | hωE
      · have := hAS (mem_boundary.mpr
          ⟨⟨ω, hωD, hvω⟩, ω', fun h ↦ hω' (Finset.mem_union_left _ h), hvω'⟩)
        exact (Finset.mem_union.mp this).resolve_left hvS
      · obtain ⟨hωE, a, ha, haR⟩ := Finset.mem_filter.mp hωE
        exact (Finset.mem_union.mp (hR ω hωE a ha v hvω haR)).resolve_left hvS
    by_cases hω'F : ω' ∈ F
    · exact hω' (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨hω'F, fun h ↦ hω' (Finset.mem_union_left _ h)⟩, v, hvω', hvR⟩))
    · exact Finset.disjoint_left.mp hRB hvR
        (mem_boundary.mpr ⟨⟨ω, hAF hω, hvω⟩, ω', hω'F, hvω'⟩)
  -- Each `T i` contains exactly one boundary vertex of `D`.
  choose α hα hαT using fun i ↦ (hTj i).2.1
  have hαs : ∀ v ∈ boundary inc D, ∃ i, α i = v := by
    have := Finset.surjOn_of_injOn_of_card_le α (s := Finset.univ) (t := boundary inc D)
      (fun i _ ↦ hα i) (fun i _ j _ hij ↦ hT i j _ (hαT i) (hij ▸ hαT j)) (by simp)
    exact fun v hv ↦ (this hv).imp fun _ h ↦ h.2
  -- The vertices of `T i` other than that boundary vertex lie on edges in `F \ D`.
  have hedge : ∀ {i x}, x ∈ T i → x = α i ∨ ∃ ω ∈ F \ D, x ∈ inc ω := fun {i x} hx ↦ by
    rcases ((hTj i).1 _ (hαT i) x hx).cases_tail with h | ⟨c, -, -, -, ω, hω, -, hxω⟩
    exacts [.inl h, .inr ⟨ω, hω, hxω⟩]
  have hverts : ∀ {v}, v ∈ boundary inc D → v ∈ verts inc D := fun h ↦ boundary_subset_verts _ h
  have hsub : ∀ {v}, v ∈ verts inc D → v ∈ verts inc F := fun h ↦ verts_mono hDF h
  have hmeet : ∀ {i x}, x ∈ T i → x ∈ verts inc D → x ∈ boundary inc D :=
    fun {i x} hx hxD ↦ by
    rcases hedge hx with rfl | ⟨ω, hω, hxω⟩
    exacts [hα i, mem_boundary.mpr
      ⟨mem_verts.mp hxD, ω, (Finset.mem_sdiff.mp hω).2, hxω⟩]
  refine ⟨hc, fun v ↦ {x | (v ∈ verts inc D ∧ v ∉ boundary inc D ∧ x = v) ∨
    ∃ i, v = α i ∧ x ∈ T i}, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro v x (⟨hv, -, rfl⟩ | ⟨i, rfl, hx⟩)
    · exact ⟨hv, hsub hv⟩
    · refine ⟨hverts (hα i), ?_⟩
      rcases hedge hx with rfl | ⟨ω, hω, hxω⟩
      exacts [hsub (hverts (hα i)),
        mem_verts.mpr ⟨ω, (Finset.mem_sdiff.mp hω).1, hxω⟩]
  · rintro u v x (⟨hu, hu', rfl⟩ | ⟨i, rfl, hx⟩) (⟨hv, hv', h⟩ | ⟨j, rfl, hx'⟩)
    · exact h
    · exact absurd (hmeet hx' hu) hu'
    · exact absurd (hmeet hx (h ▸ hv)) (h ▸ hv')
    · rw [hT i j x hx hx']
  · rintro v a (⟨hv, hv', rfl⟩ | ⟨i, rfl, ha⟩) b (⟨-, hb', rfl⟩ | ⟨j, hj, hb⟩)
    · exact .refl
    · exact absurd (hj ▸ hα j) hv'
    · exact absurd (hα i) hb'
    · obtain rfl : i = j := hT i j _ (hαT i) (hj ▸ hαT j)
      exact reflTransGen_link_mono Finset.sdiff_subset (fun x hx ↦ Or.inr ⟨i, rfl, hx⟩)
        ((hTj i).1 a ha b hb)
  · intro ω hω
    refine ⟨ω, hDF hω, fun v hv ↦ ⟨v, hv, ?_⟩⟩
    have hvD := mem_verts.mpr ⟨ω, hω, hv⟩
    by_cases hvb : v ∈ boundary inc D
    · obtain ⟨i, rfl⟩ := hαs v hvb
      exact .inr ⟨i, rfl, hαT i⟩
    · exact .inl ⟨hvD, hvb, rfl⟩
  · intro v hv
    obtain ⟨i, rfl⟩ := hαs v hv
    obtain ⟨b, hb, hbi⟩ := (hTj i).2.2
    exact ⟨b, hb, .inr ⟨i, rfl, hbi⟩⟩

/-! ### Bounded branch-width -/

/-- The number of nodes other than leaves. -/
private def nodeCount : BranchTree Ω → ℕ
  | .leaf _ => 0
  | .node l r => nodeCount l + nodeCount r + 1

/- **Sets of edges of bounded branch-width are well-quasi-ordered by rooted minors.** Suppose that
every edge has at most `n` ends. For every natural number `i` let `t i` be a branch-decomposition
of a finite set `F i` of edges such that the edges at the leaves of any subtree have at most `w`
boundary vertices. Then `F i` is a rooted minor of `F j` for some `i < j`. -/
/-- Bounded edge size and branch-width give an ascending pair for rooted minors. -/
theorem exists_isRootedMinor_of_isBranchDecomposition [DecidableEq Ω] {n w : ℕ}
    (hn : ∀ ω, (inc ω).card ≤ n) {t : ℕ → BranchTree Ω}
    (ht : ∀ i, (t i).IsBranchDecomposition (fun F ↦ (boundary inc F).card) w) :
    ∃ i j, i < j ∧ IsRootedMinor inc (t i).ground (t j).ground := by
  choose T hT hground hlink using fun i ↦ (ht i).exists_linked isConnectivity_card_boundary
  let r : BranchTree Ω → BranchTree Ω → Prop := fun s t ↦ IsRootedMinor inc s.ground t.ground
  have hr : IsPreorder _ r :=
    { refl := fun s ↦ refl_of (IsRootedMinor inc) s.ground
      trans := fun _ _ _ ↦ trans_of (IsRootedMinor inc) }
  -- The subtrees of all trees `T i`, divided into those with children and the leaves.
  let P : Set (BranchTree Ω) := {s | ∃ i, ReflTransGen BranchTree.IsChild s (T i)}
  have hP : ∀ {s}, s ∈ P → s.IsBranchDecomposition (fun F ↦ (boundary inc F).card) w :=
    fun ⟨i, h⟩ ↦ (hT i).of_subtree h
  have hPc : ∀ {c s}, s ∈ P → BranchTree.IsChild c s → c ∈ P := fun ⟨i, h⟩ hc ↦ ⟨i, .head hc h⟩
  have hPS : ∀ s ∈ P, s ∈ {s ∈ P | ∃ a b, s = .node a b} ∪ {s ∈ P | ∃ A, s = .leaf A} :=
    fun s hs ↦ by
    cases s with
    | leaf A => exact .inr ⟨hs, A, rfl⟩
    | node a b => exact .inl ⟨hs, a, b, rfl⟩
  have hwqo : ({s ∈ P | ∃ a b, s = .node a b} ∪
      {s ∈ P | ∃ A, s = .leaf A}).PartiallyWellOrderedOn r := by
    refine Set.PartiallyWellOrderedOn.of_labelled_forest (child := BranchTree.IsChild)
      (rk := nodeCount) (φ := fun t ↦ (boundary inc t.ground).card) (n := w + 1) (b := 0)
      ?_ ?_ (fun s hs c hc ↦ hPS c (hPc hs.1 hc)) (fun s hs ↦ ?_) ?_ ?_
    · rintro _ _ (⟨l, r⟩ | ⟨l, r⟩) <;> simp only [nodeCount] <;> omega
    · rw [Set.partiallyWellOrderedOn_iff_exists_lt]
      refine fun s hs ↦ (partiallyWellOrderedOn_isRootedMinor_card_le_one hn).exists_lt
        (f := fun i ↦ (s i).ground) fun i ↦ ?_
      obtain ⟨hi, A, hA⟩ := hs i
      have h := hP hi
      rw [hA] at h ⊢
      exact h.1
    · have := (hP hs.1).lam_le
      omega
    · rintro e ⟨⟨i, he⟩, -⟩ f hfe hchain
      exact isRootedMinor_of_linked (BranchTree.ground_subset_of_subtree
        (ReflTransGen.mono (fun _ _ h ↦ h.1) _ _ hchain)) hfe fun A hfA hAe ↦
        hfe.le.trans (hlink i _ e f he le_rfl hchain A hfA hAe)
    · -- Glue the two children along a subsequence on which both ascend.
      intro s hs hC
      choose hsP a b hab using hs
      obtain ⟨g₁, hg₁⟩ := hC.exists_monotone_subseq (f := a) fun i ↦ ⟨i, hab i ▸ .left _ _⟩
      obtain ⟨g₂, hg₂⟩ := hC.exists_monotone_subseq (f := b ∘ g₁) fun i ↦
        ⟨g₁ i, hab (g₁ i) ▸ .right _ _⟩
      obtain ⟨i, j, hij, h⟩ := exists_isRootedMinor_union (inc := inc)
        (L := fun i ↦ (a (g₁ (g₂ i))).ground) (R := fun i ↦ (b (g₁ (g₂ i))).ground)
        (fun i ↦ (hab _ ▸ hP (hsP (g₁ (g₂ i))) : (BranchTree.node _ _).IsBranchDecomposition _ w).1)
        (fun i ↦ hg₁ _ _ (g₂.monotone i.le_succ)) (fun i ↦ hg₂ _ _ i.le_succ)
      refine ⟨g₁ (g₂ i), g₁ (g₂ j), g₁.strictMono (g₂.strictMono hij), ?_⟩
      simp only [r, hab]
      exact h
  obtain ⟨i, j, hij, h⟩ := hwqo.exists_lt (f := T) fun i ↦ hPS _ ⟨i, .refl⟩
  exact ⟨i, j, hij, hground i ▸ hground j ▸ h⟩

end MetaMathlibExt.EdgeSet
