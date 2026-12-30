/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Integral

/-! # Continuity at zero weight and a conditional integral estimate -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Filter

example (α : Fin 1 → ℝ) : Continuous (weight (fun _ => 0) α) :=
  continuous_weight (fun _ => le_rfl) α

example (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, (∫ _t in T..2 * T, (1 : ℝ)) ≤ C * T := by
  obtain ⟨C, hC, h⟩ := integral_weight (m := 0) (β := fun _ => 0) rh (by simp)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with T ht
  have he := ht (fun _ => 0) (by simp) 1 (by simp [primeCost, varianceTerm, shiftSum])
  simpa [weight] using he

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
