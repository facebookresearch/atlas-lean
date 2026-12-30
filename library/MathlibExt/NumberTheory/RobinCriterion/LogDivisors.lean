/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.PrimePrefixes
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# The logarithm of the normalized divisor sum

For a positive integer `n` the log divisor ratio is a sum of prime gains over any finite set
containing the prime divisors of `n`. This puts `n` and an initial least common multiple on
the same set of primes.
-/

namespace MetaMathlibExt.Robin

/-- Logarithm of the ratio of the sum of the positive divisors of `n` to `n`,
using the usual totalized division and logarithm at zero. -/
@[expose] public noncomputable def logSigma (n : ℕ) : ℝ :=
  Real.log ((ArithmeticFunction.sigma 1 n : ℝ) / n)

/-- For `p ≥ 2` the logarithmic gain equals the logarithm of the ratio of
the geometric sum through exponent `a` to its last term. -/
public theorem primeGain_eq {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    primeGain p a = Real.log ((∑ j ∈ Finset.range (a + 1), (p : ℝ) ^ j) / (p : ℝ) ^ a) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : 0 < (p : ℝ) := by linarith
  have hi := inv_lt_one_of_one_lt₀ h
  have ht := pow_lt_one₀ (inv_nonneg.mpr hp0.le) hi (Nat.succ_ne_zero a)
  rw [primeGain, ← Real.log_div (sub_pos.mpr ht).ne' (sub_pos.mpr hi).ne',
    geom_sum_eq h.ne']
  congr 1
  have h1 := sub_pos.mpr h
  have h2 := sub_pos.mpr hi
  rw [inv_pow, pow_succ]
  field_simp

/-- For a nonzero natural number, sum the prime gains over any finite set
containing its prime divisors to obtain the logarithm of the divisor ratio.
This uses `ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul`. -/
public theorem logSigma_eq {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ} (hs : n.primeFactors ⊆ s) :
    logSigma n = ∑ p ∈ s, primeGain p (n.factorization p) := by
  rw [← Finsupp.sum_of_support_subset n.factorization (s := s)
    (by rwa [Nat.support_factorization]) primeGain (fun _ _ => by simp [primeGain]),
    Finsupp.sum, Nat.support_factorization, logSigma,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  have he : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  rw [he]
  push_cast
  simp only [mul_one]
  rw [← Finset.prod_div_distrib, Real.log_prod]
  · exact Finset.sum_congr rfl fun p hp =>
      (primeGain_eq (Nat.mem_primeFactors.mp hp).1.two_le _).symm
  · intro p hp
    have := (Nat.mem_primeFactors.mp hp).1.pos
    exact (div_pos (geom_sum_pos (Nat.cast_nonneg p) (Nat.succ_ne_zero _))
      (by positivity)).ne'

/-- The log divisor ratio of the least common multiple through `N` is the sum
over primes `p ≤ N` of their gains at the largest exponent with `p^a ≤ N`. -/
public theorem logSigma_lcmUpto (N : ℕ) :
    logSigma (Nat.lcmUpto N) = ∑ p ∈ Nat.primesLE N, primeGain p (Nat.log p N) := by
  have hs : (Nat.lcmUpto N).primeFactors ⊆ Nat.primesLE N := by
    intro p hp
    have h := (Nat.mem_primeFactors.mp hp).1
    refine Nat.mem_primesLE.mpr ⟨le_of_not_gt fun hl => ?_, h⟩
    have hz := Nat.factorization_lcmUpto N h
    rw [Nat.log_of_lt hl] at hz
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    exact hp hz
  rw [logSigma_eq (Nat.lcmUpto_ne_zero N) hs]
  exact Finset.sum_congr rfl fun p hp => by
    rw [Nat.factorization_lcmUpto N (Nat.prime_of_mem_primesLE hp)]

end MetaMathlibExt.Robin
