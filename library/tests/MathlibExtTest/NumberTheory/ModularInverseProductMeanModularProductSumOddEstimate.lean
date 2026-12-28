/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularInverseProductMeanModularProductSumOddEstimate

open MetaMathlibExt

-- At the endpoint k = 4 the single-log factor disappears, uniformly in both n and m.
example : ∃ C : ℝ, ∀ n m : ℕ, 3 ≤ n → Odd n → m.Coprime n →
    |(modularProductSum 4 n m : ℝ) - (n : ℝ) ^ 4 * (n.totient : ℝ) ^ 3 / 16| ≤
      C * (n : ℝ) ^ 3 * (n.totient : ℝ) ^ 3 * Real.log (Real.log n) ^ 2 := by
  obtain ⟨C, hC⟩ := modularProductSum_odd_estimate (k := 4) le_rfl
  refine ⟨C, fun n m hn ho hm => ?_⟩
  convert hC n m hn ho hm using 1 <;> norm_num

-- An odd composite modulus and k = 5 retain a half-integral exponent and one logarithm.
example : ∃ C : ℝ, ∀ m : ℕ, m.Coprime 9 →
    |(modularProductSum 5 9 m : ℝ) - 9 ^ 5 * 6 ^ 4 / 32| ≤
      C * (9 : ℝ) ^ (9 / 2 : ℝ) * 6 ^ 3 * Real.log 9 * Real.log (Real.log 9) ^ 2 := by
  obtain ⟨C, hC⟩ := modularProductSum_odd_estimate (k := 5) (by decide)
  refine ⟨C, fun m hm => ?_⟩
  have h := hC 9 m (by decide) (by decide) hm
  norm_num [show Nat.totient 9 = 6 by decide] at h ⊢
  exact h
