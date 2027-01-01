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
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Subpolynomial growth of the divisor count

For each prime power `p ^ k`, compare the number `k + 1` of divisors with `(p ^ ε) ^ k`.
Only the finitely many primes with `p ^ ε < 2` can require an extra factor, and Bernoulli's
inequality bounds that factor independently of `k`.
-/

namespace MetaMathlibExt

/-- **Subpolynomial bound for the number of divisors.** For each real $\varepsilon > 0$ there
is a constant $C > 0$ such that every natural number $n$ has at most $C n^\varepsilon$ positive
divisors, with the divisor set of $0$ taken to be empty. -/
public theorem exists_card_divisors_le_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ ε⁻¹)
  let x := (2 : ℝ) ^ ε
  have hx : 1 < x := Real.one_lt_rpow (by norm_num) hε
  let K := x / (x - 1)
  have hK : 1 ≤ K := (one_le_div (sub_pos.mpr hx)).mpr (sub_le_self _ zero_le_one)
  have hK₀ := zero_lt_one.trans_le hK
  have hlocal (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
      ((k + 1 : ℕ) : ℝ) ≤ (if p < N then K else 1) * ((p : ℝ) ^ k) ^ ε := by
    rw [← Real.rpow_pow_comm (Nat.cast_nonneg p)]
    split
    · calc
        _ ≤ x ^ (k + 1) / (x - 1) := Nat.cast_le_pow_div_sub hx _
        _ = K * x ^ k := by rw [pow_succ', mul_div_right_comm]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hK₀.le
          exact pow_le_pow_left₀ (zero_le_one.trans hx.le)
            (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le) k
    · rename_i h
      have hlarge : 2 ≤ (p : ℝ) ^ ε := by
        apply (Real.rpow_inv_le_iff_of_pos (by norm_num) (Nat.cast_nonneg p) hε).mp
        exact hN.le.trans (by exact_mod_cast le_of_not_gt h)
      rw [one_mul]
      calc
        _ ≤ (2 : ℝ) ^ k := by exact_mod_cast (show k + 1 ≤ 2 ^ k from Nat.lt_two_pow_self)
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hlarge k
  refine ⟨K ^ N, pow_pos hK₀ _, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hε.ne']
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε) = (n : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [Nat.card_divisors hn, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < N then K else 1) * ((p : ℝ) ^ n.factorization p) ^ ε :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun p hp ↦
        hlocal p (Nat.prime_of_mem_primeFactors hp).two_le _
    _ ≤ K ^ N * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hprod, ← Finset.prod_filter, Finset.prod_const]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_right₀ hK
      have hsub : n.primeFactors.filter (· < N) ⊆ Finset.range N :=
        fun _ hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      simpa using Finset.card_le_card hsub

end MetaMathlibExt
