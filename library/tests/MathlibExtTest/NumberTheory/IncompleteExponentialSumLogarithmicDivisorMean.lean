/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumLogarithmicDivisorMean

open Finset Real Filter

-- The same constant controls the lower endpoint and the interval before the next jump.
example : ∃ C : ℝ,
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, log k / k) - log n ^ 2 / 2)
      atTop (nhds ((eulerMascheroniConstant ^ 2 - C) / 2)) ∧
    ∀ x ∈ Set.Ico (2 : ℝ) 3,
      |2 - (log x ^ 2 / 2 + 2 * eulerMascheroniConstant * log x + C)| ≤
        2.1 * log x / x ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hc, h⟩ := MetaMathlibExt.exists_sum_card_divisors_div_sub_le
  refine ⟨C, hc, fun x hx => ?_⟩
  have he : ⌊x⌋₊ = 2 := (Nat.floor_eq_iff (by linarith [hx.1])).mpr (by norm_num; exact hx)
  have hs : (∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) / n) = 2 := by
    norm_num [he, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Nat.prime_two.divisors]
  simpa only [hs] using h x hx.1
