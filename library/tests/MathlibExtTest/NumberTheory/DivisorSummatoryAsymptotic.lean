/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorSummatoryAsymptotic

open MetaMathlibExt

-- The error bound specializes to integers `n ≥ 1`.
example : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(∑ m ∈ Finset.Icc 1 n, (m.divisors.card : ℝ)) -
        (n * Real.log n + (2 * Real.eulerMascheroniConstant - 1) * n)| ≤ C * Real.sqrt n := by
  obtain ⟨C, hC⟩ := divisor_summatory_asymptotic
  exact ⟨C, fun n hn => by simpa using hC n (by exact_mod_cast hn)⟩
