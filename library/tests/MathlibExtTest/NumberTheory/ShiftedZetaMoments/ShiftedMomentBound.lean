/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.ShiftedMomentBound

/-! # Named statement and the single unshifted second moment -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMomentsAMR117Problem0006Wanted Complex

example : shiftedMomentBound := shiftedMomentBound_holds

example (rh : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, 0 ≤ T →
    (∫ t in T..2 * T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) ≤ C * T * Real.log T := by
  obtain ⟨C, T₀, h⟩ := shiftedMomentBound_holds rh 1 (fun _ => 1) (by simp)
  refine ⟨C, T₀, ?_⟩
  intro T ht ht'
  have hi := h T ht (fun _ => 0) (fun _ => by simpa using div_nonneg ht' zero_le_two)
  simpa using hi

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
