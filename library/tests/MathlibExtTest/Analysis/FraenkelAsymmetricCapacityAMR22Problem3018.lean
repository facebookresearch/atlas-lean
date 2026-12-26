/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FraenkelAsymmetricCapacityAMR22Problem3018
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExtTest.Analysis.AsymmetricCapacity

open MathlibExt.Analysis.FraenkelAsymmetricCapacityAMR22Problem3018Wanted
open MeasureTheory Metric

example {n : ℕ} (hn : 3 ≤ n) (E : Set (EuclideanSpace ℝ (Fin n))) (hc : Convex ℝ E)
    (hb : Bornology.IsBounded E) (r : ℝ)
    (hv : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) = volume E) :
    capacity (ball (0 : EuclideanSpace ℝ (Fin n)) r) ≤ capacity E := by
  obtain ⟨_, _, h⟩ := convexAsymmetricCapacityBound_holds n hn
  simpa using h E hc hb r 0 le_rfl hv (by simp)

example : ∃ k : ℝ, 0 < k ∧ ∀ E : Set (EuclideanSpace ℝ (Fin 3)),
    Convex ℝ E → Bornology.IsBounded E →
    volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = volume E →
    (∀ x, ENNReal.ofReal (1 / 2) * volume (ball x 1) ≤ volume (ball x 1 \ E)) →
    capacity (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * (1 + k / 16) ≤ capacity E := by
  obtain ⟨k, hk, h⟩ := convexAsymmetricCapacityBound_holds 3 le_rfl
  refine ⟨k, hk, fun E hc hb hv ha ↦ ?_⟩
  rw [show k / 16 = k * (1 / 2 : ℝ) ^ (3 + 1 : ℕ) by ring]
  exact h E hc hb 1 (1 / 2) (by norm_num) hv ha

end MathlibExtTest.Analysis.AsymmetricCapacity
