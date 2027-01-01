/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.SiftBounds
import Mathlib.Tactic

open Real Filter MathlibExt.NumberTheory.GapCover

example : ∃ M : ℝ, 8 ≤ M ∧ ∀ᶠ R : ℕ in atTop,
    log R * (Nat.smoothNumbersUpTo (R ^ 100) (siftEnd (log R) + 1)).card ≤ (R : ℝ) ^ 100 := by
  obtain ⟨M, hM, h⟩ := eventually_siftBounds
  refine ⟨M, hM, ?_⟩
  filter_upwards [h, (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1] with R hR ht
  exact hR.smooth _ le_rfl (by
    rw [Nat.cast_pow]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))
