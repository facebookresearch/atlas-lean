/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.NeighborJoining
public import MathlibExt.Combinatorics.SimpleGraph.SplitDecompositionCanonicalDecompResidueEqZeroOfTreeLike
public import Mathlib.LinearAlgebra.Matrix.Defs

/-! # Pair-edge incidence and split metrics -/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.NeighborJoining

open SimpleGraph WantedExt.Biology.ComputationalBiology.SplitDecompositionWanted

variable {X V : Type*} [Fintype X] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical in
/-- **Pair-edge incidence matrix.** For a finite tree with at least two labels in bijection
with its leaves and internal degrees at least three, a row is an unordered pair of distinct
labels and a column is an edge. The entry is one if deleting the edge separates the two
leaves and zero otherwise. The tree, size and degree conditions specify the intended class
of trees, although the separation test itself works on any graph.

Source: R. Mihaescu and L. Pachter, *Combinatorics of least-squares trees*, PNAS 105 (2008),
Definition 1 (not read; unverified).

Source: C. Semple and M. Steel, *Cyclic permutations and evolutionary trees*, Advances in
Applied Mathematics 32 (2004), §§1–2, pp. 669–671 (not read; unverified). -/
noncomputable def pairEdgeIncidence (_hG : G.IsTree) (ι : X ≃ {v : V // G.degree v = 1})
    (_size : 2 ≤ Fintype.card X) (_deg : ∀ v, G.degree v ≠ 1 → 3 ≤ G.degree v) :
    Matrix {p : Sym2 X // ¬p.IsDiag} G.edgeSet ℝ :=
  Matrix.of fun p e => Sym2.lift
    ⟨fun x y => if (G.deleteEdges {e.val}).Reachable (ι x) (ι y) then 0 else 1,
      fun _ _ => if_congr ⟨Reachable.symm, Reachable.symm⟩ rfl rfl⟩ p.val

variable (hG : G.IsTree) (ι : X ≃ {v : V // G.degree v = 1})
    (size : 2 ≤ Fintype.card X) (deg : ∀ v, G.degree v ≠ 1 → 3 ≤ G.degree v)
    {x y : X} {a b : V}

open scoped Classical in
/-- The entry for two distinct labels and an edge of the labelled tree is one if the unique
path between the leaves traverses the edge and zero otherwise.

Source: R. Mihaescu and L. Pachter, *Combinatorics of least-squares trees*, PNAS 105 (2008),
Definition 1 (not read; unverified).

Source: A. W. M. Dress, K. T. Huber and M. Steel, *‘Lassoing’ a phylogenetic tree I: basic
properties, shellings, and covers*, Journal of Mathematical Biology 65 (2012), §2.1, p. 79,
equation (1) and the following paragraph (not read; unverified). -/
theorem pairEdgeIncidence_apply (hxy : x ≠ y) (hab : G.Adj a b) (p : G.Path (ι x) (ι y)) :
    pairEdgeIncidence hG ι size deg ⟨s(x, y), mt Sym2.mk_isDiag_iff.mp hxy⟩ ⟨s(a, b), hab⟩ =
      if s(a, b) ∈ p.val.edges then 1 else 0 := by
  simp only [pairEdgeIncidence, Matrix.of_apply, Sym2.lift_mk]
  split_ifs with hr he he
  · obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp hr
    rw [(hG.isAcyclic.subsingleton_path _ _).elim p q.toPath] at he
    exact (hq (q.edges_toPath_subset_edges he)).elim
  · rfl
  · rfl
  · exact (hr (reachable_deleteEdges_iff_exists_walk.mpr ⟨p.val, he⟩)).elim

/-- For either orientation of a tree edge, its column on distinct labels is the split metric
of the labels in the component of the first endpoint after deletion.

Source: C. Semple and M. Steel, *Cyclic permutations and evolutionary trees*, Advances in
Applied Mathematics 32 (2004), §§1–2, pp. 669–671 (not read; unverified).

Source: A. W. M. Dress, K. T. Huber and M. Steel, *‘Lassoing’ a phylogenetic tree I: basic
properties, shellings, and covers*, Journal of Mathematical Biology 65 (2012), §2.1, p. 79,
equation (1) and the following paragraph (not read; unverified). -/
theorem pairEdgeIncidence_eq_splitMetric [DecidableEq X] (hxy : x ≠ y) (hab : G.Adj a b) :
    pairEdgeIncidence hG ι size deg ⟨s(x, y), mt Sym2.mk_isDiag_iff.mp hxy⟩ ⟨s(a, b), hab⟩ =
      splitMetric (side G (fun z => (ι z).val) a b) x y := by
  classical
  let f := fun z => (ι z).val
  have left (z : X) : z ∈ side G f a b ↔ (G.deleteEdges {s(a, b)}).Reachable (f z) a := by
    simp [side]
  have right (z : X) : z ∉ side G f a b ↔ (G.deleteEdges {s(a, b)}).Reachable (f z) b := by
    rw [← Finset.mem_compl, Finset.compl_eq_univ_sdiff, ← side_swap hG hab]
    simp [side, Sym2.eq_swap (a := b) (b := a)]
  have same : (G.deleteEdges {s(a, b)}).Reachable (f x) (f y) ↔
      (x ∈ side G f a b ↔ y ∈ side G f a b) := by
    constructor
    · rw [left, left]
      exact fun h => ⟨h.symm.trans, h.trans⟩
    · intro h
      by_cases hx : x ∈ side G f a b
      · exact ((left x).mp hx).trans ((left y).mp (h.mp hx)).symm
      · exact ((right x).mp hx).trans ((right y).mp (mt h.mpr hx)).symm
  simp only [pairEdgeIncidence, Matrix.of_apply, Sym2.lift_mk, splitMetric]
  dsimp [f] at same
  split_ifs <;> tauto

end Cslib.Bioinformatics.Phylogenetics.NeighborJoining
