/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Multipliers

open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

example {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, |F M - F (-M)| ≤ A * (2 * M) := by
  obtain ⟨A, h⟩ := exists_control hF M
  refine ⟨A, ?_⟩
  simpa [sub_neg_eq_add, ← two_mul, abs_of_nonneg hM, abs_of_nonneg (mul_nonneg zero_le_two hM)]
    using h.diff (abs_of_nonneg hM).le (by rw [abs_neg, abs_of_nonneg hM] : |-M| ≤ M)
