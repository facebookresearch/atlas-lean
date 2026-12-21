/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Graph
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Spanning trees in the one-skeleton of a CW complex

A connected geometric one-skeleton has a connected incidence graph on its vertices. A choice
of actual one-cells giving a simple forest can be extended to a spanning tree of one-cells.
The output is a subcomplex, not just a choice of adjacent vertex pairs: among parallel edges
it retains the particular one already selected. Here a tree means a connected acyclic graph.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.A,
  graphs on pp. 83–84 and Proposition 1A.1 and its proof, p. 84.
  Page numbers here are those of that edition.
-/

public section

open Set Topology

namespace Topology.CWComplex

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

private abbrev incidenceGraph (C : Set X) [CWComplex C] := (OneSkeletonGraph C).toSimpleGraph

private abbrev vert (v : cell C 0) : (OneSkeletonGraph C).vertexSet := ⟨v, mem_univ _⟩

private noncomputable def tip (e : cell C 1) : cell C 0 := (exists_cellFrontier_one_eq e).choose

private noncomputable def color (v : cell C 0) := (incidenceGraph C).connectedComponentMk (vert v)

private def indices (P : Set (incidenceGraph C).ConnectedComponent) : (n : ℕ) → Set (cell C n)
  | 0 => {v | color v ∈ P}
  | 1 => {e | color (tip e) ∈ P}
  | _ + 2 => ∅

private def region (P : Set (incidenceGraph C).ConnectedComponent) : Set X :=
  {x | ∃ (n : ℕ) (i : cell C n), i ∈ indices P n ∧ x ∈ openCell n i}

omit [T2Space X] in
private lemma vertex_mem_region (P : Set (incidenceGraph C).ConnectedComponent) (v : cell C 0) :
    RelCWComplex.map 0 v ![] ∈ region P ↔ color v ∈ P := by
  have hv : RelCWComplex.map 0 v ![] ∈ openCell 0 v := by simp [openCell_zero_eq_singleton]
  refine ⟨fun ⟨n, i, hi, hx⟩ ↦ ?_, fun h ↦ ⟨0, v, h, hv⟩⟩
  have heq := eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr ⟨_, hx, hv⟩)
  cases heq
  exact hi

private lemma region_closed (P : Set (incidenceGraph C).ConnectedComponent) :
    IsClosed (region P) := by
  apply (Subcomplex.mk' C (region P) (indices P) ?_ ?_).closed
  · rintro n ⟨i, hi⟩
    rw [← cellFrontier_union_openCell_eq_closedCell]
    refine union_subset ?_ (fun x hx ↦ ⟨n, i, hi, hx⟩)
    match n with
    | 0 => simp [cellFrontier_zero_eq_empty]
    | 1 =>
      obtain ⟨w, hw⟩ := (exists_cellFrontier_one_eq i).choose_spec
      change cellFrontier 1 i = closedCell 0 (tip i) ∪ closedCell 0 w at hw
      have hpath : (incidenceGraph C).Reachable (vert (tip i)) (vert w) := by
        by_cases h : vert (tip i) = vert w
        · rw [h]
        · exact SimpleGraph.Adj.reachable (G := incidenceGraph C) ⟨h, i, hw⟩
      rw [hw, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton]
      refine union_subset (singleton_subset_iff.mpr ((vertex_mem_region P _).mpr hi))
        (singleton_subset_iff.mpr ((vertex_mem_region P _).mpr ?_))
      rw [← show color (tip i) = color w from SimpleGraph.ConnectedComponent.sound hpath]
      exact hi
    | n + 2 => exact hi.elim
  · ext x
    simp only [region, mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]

omit [T2Space X] in
private lemma indices_compl {P : Set (incidenceGraph C).ConnectedComponent} {n : ℕ} (hn : n ≤ 1)
    (i : cell C n) : i ∈ indices Pᶜ n ↔ i ∉ indices P n := by
  match n with
  | 0 | 1 => rfl
  | n + 2 => omega

private lemma region_sep (P : Set (incidenceGraph C).ConnectedComponent) :
    (skeleton C 1 : Set X) ⊆ region P ∪ region Pᶜ ∧ Disjoint (region P) (region Pᶜ) := by
  constructor
  · intro x hx
    obtain ⟨n, hn, i, hi⟩ := mem_skeleton_iff.mp hx
    have h : n ≤ 1 := by exact_mod_cast hn
    by_cases hc : i ∈ indices P n
    · exact .inl ⟨n, i, hc, hi⟩
    · exact .inr ⟨n, i, (indices_compl h i).mpr hc, hi⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨n, i, hi, hx⟩ ⟨m, j, hj, hy⟩
    have heq := eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr ⟨_, hx, hy⟩)
    cases heq
    cases n with
    | zero => exact hj hi
    | succ n => cases n with
      | zero => exact hj hi
      | succ n => exact hi.elim

/-- **Edge paths connect the vertices of a connected CW graph.** Let $C$ be a CW complex in a
Hausdorff space. Suppose the geometric one-skeleton of $C$ is nonempty and connected. Form the
simple graph on its vertices in which two distinct vertices are adjacent if a one-cell has them
as endpoints. This graph is connected: it has a vertex and every two vertices can be joined by a
finite edge walk.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=93),
online edition, §1.A, proof of Proposition 1A.1, p. 84, for edge reachability in a connected
one-dimensional CW complex. Here this applies to the geometric one-skeleton. -/
theorem oneSkeletonGraph_connected (hC : IsConnected (skeleton C 1 : Set X)) :
    (OneSkeletonGraph C).toSimpleGraph.Connected := by
  have nonempty : Nonempty (cell C 0) := by
    obtain ⟨x, hx⟩ := hC.nonempty
    obtain ⟨n, hn, i, hi⟩ := mem_skeleton_iff.mp hx
    have : n ≤ 1 := by exact_mod_cast hn
    match n with
    | 0 => exact ⟨i⟩
    | 1 => exact ⟨tip i⟩
    | n + 2 => omega
  have : Nonempty (OneSkeletonGraph C).vertexSet := ⟨vert nonempty.some⟩
  constructor
  intro v w
  apply SimpleGraph.ConnectedComponent.exact
  let P : Set (incidenceGraph C).ConnectedComponent := {(incidenceGraph C).connectedComponentMk v}
  obtain ⟨hcov, hd⟩ := region_sep P
  have hv (u : (OneSkeletonGraph C).vertexSet) : RelCWComplex.map 0 u.val ![] ∈ skeleton C 1 :=
    mem_skeleton_iff.mpr ⟨0, by simp, u.val, by simp [openCell_zero_eq_singleton]⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC.isPreconnected _ _
    (region_closed P) (region_closed Pᶜ) hcov (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact ((vertex_mem_region P w.val).mp (h (hv w))).symm
  · exact ((vertex_mem_region Pᶜ v.val).mp (h (hv v)) rfl).elim

private abbrev verts (C : Set X) [CWComplex C] := (OneSkeletonGraph C).vertexSet

private noncomputable def ends (e : cell C 1) : Sym2 (verts C) :=
  s(vert (tip e), vert ((exists_cellFrontier_one_eq e).choose_spec.choose))

omit [T2Space X] in
private lemma ends_eq_iff (e : cell C 1) (u v : verts C) :
    ends e = s(u, v) ↔ (OneSkeletonGraph C).IsLink e u.val v.val := by
  let a := tip e
  let b := (exists_cellFrontier_one_eq e).choose_spec.choose
  have hab : (OneSkeletonGraph C).IsLink e a b :=
    (exists_cellFrontier_one_eq e).choose_spec.choose_spec
  rw [hab.isLink_iff]
  change s(vert a, vert b) = s(u, v) ↔ _
  simp only [Sym2.eq_iff, Subtype.ext_iff]

private def spanningIndices (D : Set (cell C 1)) : (n : ℕ) → Set (cell C n)
  | 0 => univ
  | 1 => D
  | _ + 2 => ∅

private def spanningSubcomplex (D : Set (cell C 1)) : Subcomplex C := by
  let J := spanningIndices D
  refine Subcomplex.mk' C (⋃ (n : ℕ) (i : J n), openCell (C := C) n i.val) J ?_ rfl
  rintro n ⟨i, hi⟩
  rw [← cellFrontier_union_openCell_eq_closedCell]
  refine union_subset ?_ (subset_iUnion_of_subset n
    (subset_iUnion_of_subset (⟨i, hi⟩ : J n) subset_rfl))
  match n with
  | 0 => simp [cellFrontier_zero_eq_empty]
  | 1 =>
    obtain ⟨a, b, hab⟩ := exists_cellFrontier_one_eq i
    have hv (v : cell C 0) : closedCell 0 v ⊆ ⋃ (n : ℕ) (j : J n), openCell (C := C) n j.val := by
      refine subset_iUnion_of_subset 0 (subset_iUnion_of_subset (⟨v, mem_univ _⟩ : J 0) ?_)
      rw [closedCell_zero_eq_singleton, openCell_zero_eq_singleton]
    rw [hab]
    exact union_subset (hv a) (hv b)
  | n + 2 => exact hi.elim

/-- **Extending a forest of one-cells to a spanning tree in a CW graph.** Let $C$ be a CW
complex in a Hausdorff space, with nonempty connected geometric one-skeleton. Select a set $D$
of its one-cells with no loops, no parallel edges and no cycles. There is a subcomplex $A$ of $C$
containing all vertices, all the selected one-cells, and no cells in dimensions two or higher.
The graph on those vertices with the one-cells of $A$ as edges is simple and is a tree: it is
connected and has no cycles.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=93),
online edition, §1.A, Proposition 1A.1 and its proof, p. 84, for extending a given subtree in a
connected CW graph. Hatcher uses contractibility to define a tree. The conclusion here is about
edge incidence, and the prescribed forest need not be connected. -/
theorem exists_spanningTree_subcomplex (hC : IsConnected (skeleton C 1 : Set X))
    (D : Set (cell C 1)) (hS : ((OneSkeletonGraph C).restrict D).Simple)
    (hD : ((OneSkeletonGraph C).restrict D).toSimpleGraph.IsAcyclic) :
    ∃ A : Subcomplex C, A.I 0 = univ ∧ D ⊆ A.I 1 ∧ (∀ n, A.I (n + 2) = ∅) ∧
      ((OneSkeletonGraph C).restrict (A.I 1)).Simple ∧
      ((OneSkeletonGraph C).restrict (A.I 1)).toSimpleGraph.IsTree := by
  classical
  let G := OneSkeletonGraph C
  have hle : (G.restrict D).toSimpleGraph ≤ G.toSimpleGraph := fun _ _ h ↦
    ⟨h.1, h.2.imp fun _ h' ↦ h'.2⟩
  obtain ⟨T, hDT, hTG, hT⟩ :=
    (oneSkeletonGraph_connected hC).exists_isTree_le_of_le_of_isAcyclic hle hD
  -- Take a representative for each edge of the simple tree, preferring the prescribed ones.
  have lift (z : T.edgeSet) : ∃ e : cell C 1, ends e = z.val := by
    obtain ⟨z, hz⟩ := z
    induction z using Sym2.inductionOn with | _ u v =>
      obtain ⟨_, e, he⟩ := hTG ((T.mem_edgeSet).mp hz)
      exact ⟨e, (ends_eq_iff ..).mpr he⟩
  let pick (z : T.edgeSet) : cell C 1 :=
    if h : ∃ e ∈ D, ends e = z.val then h.choose else (lift z).choose
  have pick_ends (z : T.edgeSet) : ends (pick z) = z.val := by
    dsimp [pick]
    split <;> rename_i h
    · exact h.choose_spec.2
    · exact (lift z).choose_spec
  let S := range pick
  have hSimple : (G.restrict S).Simple := by
    refine @Graph.Simple.mk _ _ _ ?_ ?_
    · constructor
      rintro e v ⟨⟨z, rfl⟩, hv⟩
      have hz : s(vert v, vert v) ∈ T.edgeSet :=
        ((pick_ends z).symm.trans ((ends_eq_iff _ (vert v) (vert v)).mpr hv)) ▸ z.2
      exact (T.mem_edgeSet.mp hz).ne rfl
    · rintro _ _ u v ⟨⟨z, rfl⟩, hz⟩ ⟨⟨w, rfl⟩, hw⟩
      apply congrArg pick
      apply Subtype.ext
      calc z.val = ends (pick z) := (pick_ends z).symm
           _ = s(vert u, vert v) := (ends_eq_iff ..).mpr hz
           _ = ends (pick w) := ((ends_eq_iff ..).mpr hw).symm
           _ = w.val := pick_ends w
  have contains : D ⊆ S := by
    intro e he
    obtain ⟨a, b, hab⟩ := exists_cellFrontier_one_eq e
    have hlink : (G.restrict D).IsLink e a b := ⟨he, hab⟩
    have hab' : a ≠ b := hlink.adj.ne
    have hmem : ends e ∈ T.edgeSet := by
      rw [(ends_eq_iff e (vert a) (vert b)).mpr hab, T.mem_edgeSet]
      exact hDT ⟨fun h ↦ hab' (congrArg Subtype.val h), e, hlink⟩
    let z : T.edgeSet := ⟨ends e, hmem⟩
    refine ⟨z, ?_⟩
    have hpD : pick z ∈ D := by
      have hz : ∃ v ∈ D, ends v = z.val := ⟨e, he, rfl⟩
      simpa only [pick, dite_eq_left hz] using hz.choose_spec.1
    have hends : ends (pick z) = s(vert a, vert b) := (pick_ends z).trans ((ends_eq_iff ..).mpr hab)
    exact Graph.IsLink.eq (G := G.restrict D) ⟨hpD, (ends_eq_iff ..).mp hends⟩ hlink
  have hgraph : (G.restrict S).toSimpleGraph = T := by
    ext u v
    constructor
    · rintro ⟨_, e, ⟨z, rfl⟩, he⟩
      exact T.mem_edgeSet.mp (((pick_ends z).symm.trans ((ends_eq_iff ..).mpr he)) ▸ z.2)
    · intro h
      let z : T.edgeSet := ⟨s(u, v), T.mem_edgeSet.mpr h⟩
      exact ⟨h.ne, pick z, ⟨z, rfl⟩, (ends_eq_iff ..).mp (pick_ends z)⟩
  exact ⟨spanningSubcomplex S, rfl, contains, fun _ ↦ rfl, hSimple, hgraph ▸ hT⟩

end Topology.CWComplex
