/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityLeastScalingEqBaseConstant
import Mathlib.Data.Nat.Choose.Central

/-!
# Least rescaling for the central binomial series

Starting with an integral rescaling by eight, recover the optimal factor four.
-/

open MetaMathlibExt.HypergeometricNIntegrality
open MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityWanted

private lemma central (n : ℕ) :
    4 ^ n * (ascPochhammer ℚ n).eval (1 / 2) =
      (n.centralBinom : ℚ) * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((n : ℚ) + 1) * (n + 1).centralBinom =
        2 * (2 * (n : ℚ) + 1) * n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [pow_succ, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    linear_combination (4 * ((1 : ℚ) / 2 + n)) * ih - (n.factorial : ℚ) * h

private lemma integral : NIntegral {1 / 2} {1} := by
  refine ⟨8, by norm_num, fun n => ⟨↑(2 ^ n * n.centralBinom : ℕ), ?_⟩⟩
  simp only [pochhammerCoeff, Multiset.map_singleton, Multiset.prod_singleton,
    ascPochhammer_eval_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (8 : ℚ) = 2 * 4 by norm_num, mul_pow, mul_assoc, ← mul_div_assoc, central,
    mul_div_cancel_right₀ _ (by exact_mod_cast n.factorial_ne_zero)]
  norm_cast

private lemma base_four : baseConstant {1 / 2} {1} = 4 := by
  have half : (1 / 2 : ℚ).den = 2 := by rw [one_div, Rat.inv_ofNat_den]
  have he : exceptionalPrimes {1 / 2} {1} = {2} := by
    ext p
    rw [mem_exceptionalPrimes, Finset.mem_singleton]
    have hd : paramDenLcm {1 / 2} {1} = 2 := by
      norm_num [half, paramDenLcm, Multiset.lcm_cons, ← Multiset.cons_zero]
    rw [hd]
    simp only [Multiset.card_singleton]
    constructor
    · rintro ⟨hp, h | h⟩
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      · have := hp.two_le
        omega
    · rintro rfl
      exact ⟨Nat.prime_two, Or.inl dvd_rfl⟩
  have hl : lambda {1 / 2} {1} 2 = -1 := by
    norm_num [half, lambda, Multiset.filter_singleton]
  norm_num [half, baseConstant, he, hl]

private lemma least_four :
    GoodScaling {1 / 2} {1} 4 ∧
      ∀ C : ℚ, 0 < C → GoodScaling {1 / 2} {1} C → 4 ≤ C := by
  rw [← base_four]
  refine least_scaling_eq_baseConstant _ _ ?_ ?_ integral ?_ ?_ ?_
  · intro t ht k
    obtain rfl := Multiset.mem_singleton.mp ht
    linarith [Nat.cast_nonneg (α := ℚ) k]
  · intro t ht k
    obtain rfl := Multiset.mem_singleton.mp ht
    linarith [Nat.cast_nonneg (α := ℚ) k]
  · simp
  · norm_num
  · norm_num

example (n : ℕ) : ∃ m : ℤ, 4 ^ n * pochhammerCoeff {1 / 2} {1} n = (m : ℚ) :=
  least_four.1 n

example : ¬GoodScaling {1 / 2} {1} (7 / 2) := by
  intro h
  have := least_four.2 (7 / 2) (by norm_num) h
  norm_num at this
