/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.UnitSquareInComplement

/-!
# Applying the unit-square theorem

For a unit-distance-free set the two side vectors have length one and are perpendicular.
The four translated corners avoid the set.
-/

open MathlibExt.Geometry.UnitSquareInComplementErdosProblem214Wanted

example (S : Set (EuclideanSpace ℝ (Fin 2))) (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) :
    ∃ p u v : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
      p ∉ S ∧ p + u ∉ S ∧ p + v ∉ S ∧ p + u + v ∉ S := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, huv, hu, hv, rfl⟩ :=
    unitDistanceAvoidingComplementHasUnitSquare_holds S h
  refine ⟨a, b - a, d - a, ?_, ?_, huv, ha, ?_, ?_, ?_⟩
  · simpa [dist_eq_norm'] using hu
  · simpa [dist_eq_norm'] using hv
  · simpa using hb
  · simpa using hd
  · simpa using hc
