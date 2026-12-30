/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WeightedDirichletConvolutionBFreeDivisorSumAsymptotic

import MathlibExt.NumberTheory.DivisorSummatoryAsymptotic

/-!
# Error bounds for square-free, variable-exponent, and fifth-power-free divisor sums
-/

namespace MathlibExtTest.NumberTheory.WeightedDirichletConvolutionBFreeDivisorSumAsymptotic

open MetaMathlibExt Filter Asymptotics

private noncomputable def errorTerm (κ : ℕ → ℕ) (β x : ℝ) :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (bFreeIndicator κ n : ℝ) * n.divisors.card) -
    (∏' p : Nat.Primes, (1 - (κ p + 1) / (p : ℝ) ^ κ p + κ p / (p : ℝ) ^ (κ p + 1))) *
      x * Real.log x - β * x

example : ∃ β : ℝ, errorTerm (fun _ => 2) β =O[atTop] fun x => x ^ (3 / 5 : ℝ) := by
  obtain ⟨β, h, _⟩ := bFree_divisor_sum_asymptotic (κ := fun _ => 2) (K := 2)
    le_rfl (fun _ _ => le_rfl) ⟨2, Nat.prime_two, rfl⟩
  refine ⟨β, ?_⟩
  rw [show (3 / 5 : ℝ) = 1 / 2 + 1 / 10 by norm_num]
  exact h (by decide) (1 / 10) (by norm_num)

private def exponents (p : ℕ) := if p = 2 then 3 else 4

example : ∃ β : ℝ, errorTerm exponents β =O[atTop] fun x => x ^ (3 / 8 : ℝ) := by
  obtain ⟨β, h, _⟩ := bFree_divisor_sum_asymptotic (κ := exponents) (K := 3) (by decide)
    (fun p _ => by unfold exponents; split <;> decide) ⟨2, Nat.prime_two, rfl⟩
  refine ⟨β, ?_⟩
  rw [show (3 / 8 : ℝ) = 1 / 3 + 1 / 24 by norm_num]
  exact h le_rfl (1 / 24) (by norm_num)

example : ∃ β : ℝ, errorTerm (fun _ => 5) β =O[atTop] fun x => x ^ (3 / 5 : ℝ) := by
  obtain ⟨β, _, h⟩ := bFree_divisor_sum_asymptotic (κ := fun _ => 5) (K := 5)
    (by decide) (fun _ _ => le_rfl) ⟨2, Nat.prime_two, rfl⟩
  apply Exists.intro β
  have hd : (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)) - x * Real.log x -
      (2 * Real.eulerMascheroniConstant - 1) * x) =O[atTop] fun x => x ^ (1 / 2 : ℝ) := by
    obtain ⟨C, hC⟩ := divisor_summatory_asymptotic
    apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg x)]
    simpa only [sub_sub] using hC x hx
  rw [show (3 / 5 : ℝ) = 1 / 2 + 1 / 10 by norm_num]
  exact h (by decide) (1 / 2) (by norm_num) hd (1 / 10) (by norm_num)

end MathlibExtTest.NumberTheory.WeightedDirichletConvolutionBFreeDivisorSumAsymptotic
