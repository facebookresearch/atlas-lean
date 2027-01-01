/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.DiameterPairsCountErdosProblem223SpatialDiameterPairsMaxHolds
import Mathlib.Tactic.NormNum

/-!
# Tests for diameter pairs in three-dimensional space

At the smallest case `n = 4` the maximum counts all twelve ordered pairs of distinct points, so
some four points of `ℝ³` of diameter `1` are pairwise at distance `1`. At `n = 5` the maximum is
sixteen, less than the twenty ordered pairs of distinct points, so no five points of `ℝ³` are
pairwise at distance `1`.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.DiameterPairsCountErdosProblem223SpatialDiameterPairsMaxHolds

open MathlibExt.Geometry.DiameterPairsCountErdosProblem223Wanted

/-- The bound for four points is attained by all pairs of a regular tetrahedron. -/
example : ∃ A : Finset (EuclideanSpace ℝ (Fin 3)), A.card = 4 ∧
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = 1 := by
  classical
  obtain ⟨A, hA, -, h⟩ := (spatialDiameterPairsMax_holds 4 le_rfl).2
  refine ⟨A, hA, fun x hx y hy hxy => ?_⟩
  have hsub := Finset.filter_subset (fun p => dist p.1 p.2 = 1) A.offDiag
  have hcard : (A.offDiag.filter fun p => dist p.1 p.2 = 1).card = A.offDiag.card := by
    rw [Finset.offDiag_card, hA]
    unfold unitPairCount at h
    convert h
  have hmem : (x, y) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
  rw [← Finset.eq_of_subset_of_card_le hsub hcard.ge] at hmem
  exact (Finset.mem_filter.mp hmem).2

/-- No five points are pairwise at distance `1`. -/
example (A : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A.card = 5) :
    ¬ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = 1 := by
  classical
  intro h
  have hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1 := by
    intro x hx y hy
    by_cases hxy : x = y
    · rw [hxy, dist_self]; exact zero_le_one
    · exact (h x hx y hy hxy).le
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hdiam : Metric.diam (A : Set (EuclideanSpace ℝ (Fin 3))) = 1 := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one hle) ?_
    rw [← h x hx y hy hxy]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
  have hbound := (spatialDiameterPairsMax_holds 5 (by norm_num)).1 A hA hdiam
  have hcount : unitPairCount A = A.offDiag.card := by
    unfold unitPairCount
    convert congrArg Finset.card (Finset.filter_true_of_mem fun p hp => ?_)
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
    exact h _ h1 _ h2 h3
  rw [hcount, Finset.offDiag_card, hA] at hbound
  norm_num at hbound

end MathlibExtTest.Geometry.DiameterPairsCountErdosProblem223SpatialDiameterPairsMaxHolds
