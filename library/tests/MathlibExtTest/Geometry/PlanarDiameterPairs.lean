/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.PlanarDiameterPairs

/-!
# Tests for diameter pairs in the plane

At the threshold of three points the bound is attained by an equilateral triangle. With four
points at most eight of the twelve ordered pairs of distinct points can realise the diameter.
-/

open MathlibExt.Geometry.DiameterPairsCountErdosProblem223Wanted

example : ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = 3 ∧
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = 1 := by
  classical
  obtain ⟨A, hc, _, he⟩ := (planarDiameterPairsMax_holds 3 le_rfl).2
  have h : (A.offDiag.filter fun p => dist p.1 p.2 = 1) = A.offDiag := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset ..)
    rw [Finset.offDiag_card, hc]
    exact he.ge
  refine ⟨A, hc, ?_⟩
  intro x hx y hy hxy
  exact Finset.filter_eq_self.mp h (x, y) (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩)

example (A : Finset (EuclideanSpace ℝ (Fin 2))) (hc : A.card = 4)
    (hd : Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) = 1) :
    unitPairCount A ≤ 8 ∧ unitPairCount A < A.offDiag.card := by
  have h := (planarDiameterPairsMax_holds 4 (by decide)).1 A hc hd
  rw [Finset.offDiag_card, hc]
  omega
