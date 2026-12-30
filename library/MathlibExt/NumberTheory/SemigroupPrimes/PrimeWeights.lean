/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.Hyperbola
public import MathlibExt.NumberTheory.SemigroupPrimes.RoughPhase
public import Mathlib.NumberTheory.Chebyshev

/-!
# From rough numbers to primes

For `z ≥ 32`, `T ≥ exp z`, and `‖f n‖ ≤ 1` on the natural numbers, split the
rough numbers at `T / z²` to bound the cost of replacing the logarithmic weight.
Proper factorizations account for the difference between logarithm and von Mangoldt
weights. The two Chebyshev functions control the small primes and higher prime powers.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Real Chebyshev
open scoped ArithmeticFunction

/-- The sum of `log p * f p` over natural primes `p` up to `⌊T⌋₊`, with complex values. -/
def primeSum (T : ℝ) (f : ℕ → ℂ) :=
  ∑ n ∈ (⌊T⌋₊).primesLE, (Real.log n : ℂ) * f n

variable {T z : ℝ} {f : ℕ → ℂ}

private theorem small_card (hz : 0 < z) (hT : 0 < T) :
    (((sifted z ⌊T⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ T / z ^ 2)).card : ℝ) ≤ T / z ^ 2 := by
  have he : (sifted z ⌊T⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ T / z ^ 2) ⊆
      Ioc 0 ⌊T / z ^ 2⌋₊ := by
    intro n hn
    obtain ⟨h, h'⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨(mem_sifted.mp h).1.1, (Nat.le_floor_iff (by positivity)).mpr h'⟩
  have h := card_le_card he
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (Nat.le_floor_iff (by positivity)).mp h

private theorem log_gap (hz : 32 ≤ z) (hT : exp z ≤ T) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ sifted z ⌊T⌋₊, (Real.log n : ℂ) * f n) -
      (Real.log T : ℂ) * ∑ n ∈ sifted z ⌊T⌋₊, f n‖ ≤
        T / z ^ 2 * Real.log T + T * (boxConstant / z) * (2 * Real.log z) := by
  have hz' : 0 < z := by linarith
  have ht := (exp_pos _).trans_le hT
  have hl : 0 ≤ Real.log T := log_nonneg ((one_le_exp_iff.mpr hz'.le).trans hT)
  have hu : 0 ≤ Real.log z := log_nonneg (by linarith)
  rw [norm_sub_rev, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ sifted z ⌊T⌋₊, ((if (n : ℝ) ≤ T / z ^ 2 then Real.log T else 0) +
        2 * Real.log z) := by
      refine norm_sum_le_of_le _ fun n hn => ?_
      obtain ⟨⟨h, h'⟩, _⟩ := mem_sifted.mp hn
      have hm := log_le_log (by positivity) ((Nat.le_floor_iff ht.le).mp h')
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hm)]
      refine (mul_le_of_le_one_right (sub_nonneg.mpr hm) (hf n)).trans ?_
      split
      · linarith [log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast h)]
      · next hn' =>
          have he := log_le_log (by positivity) (le_of_not_ge hn')
          rw [log_div ht.ne' (by positivity), log_pow] at he
          push_cast at he
          linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (small_card hz' ht) hl)
        (mul_le_mul_of_nonneg_right (card_bound hz hT (Subset.refl _)) (by positivity))

private theorem prime_difference (T z : ℝ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖primeSum T f - ∑ n ∈ sifted z ⌊T⌋₊, (Λ n : ℂ) * f n‖ ≤
      theta (exp z) + (psi T - theta T) := by
  rw [primeSum, Nat.primesLE_eq_filter_Ioc_zero, sifted, sum_filter, sum_filter,
    ← sum_sub_distrib, psi_sub_theta_eq_sum_not_prime]
  have he : (∑ n ∈ Ioc 0 ⌊T⌋₊ with n.Prime ∧ ¬n.IsRough ⌊exp z⌋₊, Real.log n) ≤ theta (exp z) := by
    rw [theta_eq_sum_primesLE]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => log_nonneg ?_)
    · intro n hn
      obtain ⟨_, hp, hr⟩ := mem_filter.mp hn
      exact Nat.mem_primesLE.mpr ⟨le_of_not_gt (mt hp.isRough_iff.mpr hr), hp⟩
    · exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  refine le_trans ?_ (add_le_add he le_rfl)
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine norm_sum_le_of_le _ fun n _ => ?_
  have h := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have hh := mul_le_of_le_one_right h (hf n)
  by_cases hp : n.Prime
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at *
    by_cases hr : n.IsRough ⌊exp z⌋₊
    · simp [hp, hr]
    · simp only [hp, hr, not_false_eq_true, not_true_eq_false, and_self, ↓reduceIte,
        sub_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
      exact hh
  · by_cases hr : n.IsRough ⌊exp z⌋₊
    · simp [hp, hr, Real.norm_eq_abs, abs_of_nonneg h, hh]
    · simp [hp, hr, h]

/-- Let `z ≥ 32`, `T ≥ exp z`, and `‖f n‖ ≤ 1` for all natural `n`. The norm of the
logarithm-weighted prime sum is at most the sum of the Chebyshev terms `θ(exp z) + ψ(T) - θ(T)`,
the weight error `T * log T / z² + 2 * T * boxConstant * log z / z`, `log T` times the norm of the
sum of `f` on `sifted z ⌊T⌋₊`, and the norm of the sum of `pairWeight f` on `pairs z T`. -/
theorem log_approx (hz : 32 ≤ z) (hT : exp z ≤ T) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖primeSum T f‖ ≤
      theta (exp z) + (psi T - theta T) +
      (T / z ^ 2 * Real.log T + T * (boxConstant / z) * (2 * Real.log z)) +
      Real.log T * ‖∑ n ∈ sifted z ⌊T⌋₊, f n‖ +
      ‖∑ x ∈ pairs z T, pairWeight f x‖ := by
  have hl := log_nonneg ((one_le_exp_iff.mpr (by linarith : 0 ≤ z)).trans hT)
  have h := norm_le_norm_sub_add (primeSum T f) (∑ n ∈ sifted z ⌊T⌋₊, (Λ n : ℂ) * f n)
  have h1 := norm_le_norm_sub_add (∑ n ∈ sifted z ⌊T⌋₊, (Real.log n : ℂ) * f n)
    ((Real.log T : ℂ) * ∑ n ∈ sifted z ⌊T⌋₊, f n)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl] at h1
  rw [sum_pairs, norm_sub_rev]
  have h2 := norm_le_norm_sub_add (∑ n ∈ sifted z ⌊T⌋₊, (Λ n : ℂ) * f n)
    (∑ n ∈ sifted z ⌊T⌋₊, (Real.log n : ℂ) * f n)
  linarith only [h, h1, h2, log_gap hz hT hf, prime_difference T z hf]

end MetaMathlibExt.SemigroupPrimes
