/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalShiftedReciprocalSums

open MathlibExt.NumberTheory.ShiftedReciprocalSumIrrationalErdosProblem266Wanted

-- Unfolding the original proposition gives the expected counterexample, including t = 1.
example : ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧ Summable (fun n => (1 : ℝ) / a n) ∧
    ∀ t : ℕ, 0 < t → ¬ Irrational (∑' n, (1 : ℝ) / (a n + t)) := by
  classical
  have h := existsShiftWithIrrationalReciprocalSum_refuted
  unfold existsShiftWithIrrationalReciprocalSum at h
  push Not at h
  simpa only [Nat.succ_le_iff] using h
