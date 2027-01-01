/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.TwoTermSemiprimeCount

open MetaMathlibExt Real Filter

-- The expansion applies at a real cutoff, without rounding the logarithms.
example : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    |(almostPrimeCounting 2 ⌊x⌋₊ : ℝ) - x / log x *
      (log (log x) + meisselMertensConstant + (log (log x) + (meisselMertensConstant - 1 -
        eulerMascheroniConstant - ∑' p : Nat.Primes,
          log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))) / log x)| ≤
      C * (x * log (log x) / log x ^ 3) := by
  obtain ⟨C, _, h⟩ := semiprime_count_two_terms
  refine ⟨C, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually h, eventually_gt_atTop 0] with x hx hp
  rwa [exp_log hp] at hx
