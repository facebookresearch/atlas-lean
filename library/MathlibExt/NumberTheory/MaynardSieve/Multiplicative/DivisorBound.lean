/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# The divisor bound

For every `ε > 0` there is `C > 0` with `d(n) ≤ C n ^ ε` for all `n ≥ 1`, where `d(n)` is the
number of positive divisors of `n`.

The proof is the classical one: `d(n) / n ^ ε = ∏_{p ^ a ∥ n} (a + 1) / p ^ (a ε)`. A factor with
`p ^ ε ≥ 2` is at most `1`, and every factor is at most `max 1 (1 / (ε log 2))`; fewer than
`2 ^ (1 / ε)` primes satisfy `p ^ ε < 2`.

## References

* [G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*
  (Theorem 315)][hardy2008introduction]
-/

@[expose] public section

open Finset

namespace MathlibExt.NumberTheory.MaynardSieve

private theorem add_one_le_factor {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if (p : ℝ) ^ ε < 2 then max 1 (1 / (ε * Real.log 2)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with h
  · set K := max 1 (1 / (ε * Real.log 2))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 1 + a * (ε * Real.log 2) ≤ ((p : ℝ) ^ ε) ^ a := by
      calc 1 + a * (ε * Real.log 2) ≤ Real.exp (a * (ε * Real.log 2)) := by
            linarith [Real.add_one_le_exp (a * (ε * Real.log 2))]
        _ = ((2 : ℝ) ^ ε) ^ a := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              Real.rpow_def_of_pos (by norm_num)]
            ring_nf
        _ ≤ ((p : ℝ) ^ ε) ^ a :=
            pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) a
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK2 : 1 ≤ K * (ε * Real.log 2) := by
      have : 1 / (ε * Real.log 2) ≤ K := le_max_right _ _
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ K * 1 + K * (ε * Real.log 2) * a := by nlinarith
      _ = K * (1 + a * (ε * Real.log 2)) := by ring
      _ ≤ K * ((p : ℝ) ^ ε) ^ a := mul_le_mul_of_nonneg_left h1 (by positivity)
  · replace h := not_lt.mp h
    rw [one_mul]
    calc (a : ℝ) + 1 ≤ 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) h a

/-- **The divisor bound.** For every real `ε > 0` there is `C > 0` such that every `n ≥ 1` has at
most `C * n ^ ε` positive divisors.

Source: [G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*
(Theorem 315)][hardy2008introduction]: `d(n) = O(n ^ δ)` for every `δ > 0`. -/
theorem card_divisors_le_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K := max 1 (1 / (ε * Real.log 2)) with hKdef
  set T := ⌊(2 : ℝ) ^ (1 / ε)⌋₊
  have hK1 : 1 ≤ K := le_max_left _ _
  refine ⟨K ^ T, by positivity, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hn_eq : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod,
      ← Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    refine prod_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
      Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  rw [Nat.card_divisors hn0, Nat.cast_prod, hn_eq]
  push_cast
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, ((if (p : ℝ) ^ ε < 2 then K else 1) *
          ((p : ℝ) ^ ε) ^ (n.factorization p)) :=
        prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun p hp ↦ add_one_le_factor hε (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then K else 1)) *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := prod_mul_distrib
    _ ≤ K ^ T * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ ↦ by positivity)
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        refine pow_le_pow_right₀ hK1 ?_
        calc (n.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ^ ε < 2).card ≤ (Icc 1 T).card := by
              refine card_le_card fun p hp ↦ ?_
              obtain ⟨hp, hsmall⟩ := mem_filter.mp hp
              have hpp := Nat.prime_of_mem_primeFactors hp
              refine mem_Icc.mpr ⟨hpp.one_lt.le, Nat.le_floor ?_⟩
              have h := Real.rpow_lt_rpow (by positivity) hsmall (one_div_pos.mpr hε)
              rw [← Real.rpow_mul (Nat.cast_nonneg p), mul_one_div_cancel hε.ne',
                Real.rpow_one] at h
              exact h.le
          _ = T := by simp

end MathlibExt.NumberTheory.MaynardSieve
