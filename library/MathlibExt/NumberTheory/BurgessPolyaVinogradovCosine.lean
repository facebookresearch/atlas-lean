/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine.Logarithms
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# An explicit cosine-weighted reciprocal prime sum

Suppose the mean of `|cos t - K|` over `[0, 2π]` is `1 - K`. For `0 < α ≤ 1` and real
`τ`, we bound the sum of `|cos (τ * log p) - K| / p` over primes `p ≤ exp (1 / α)`.
A factorial estimate controls the change of weights when smoothing at real part
`1 + α / 2`. The remaining terms in the prime-power sum are nonnegative.
-/

open Real Finset

namespace MetaMathlibExt

open ZetaTruncation AbsoluteCosine

private theorem factorial_sum (N : ℕ) :
    ∑ p ∈ N.primesLE, (N.factorial.factorization p : ℝ) * log p ≤ N * log N := by
  have hs : N.primesLE ⊆ N.factorial.primeFactors := by
    intro p hp
    obtain ⟨hn, h⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h, Nat.dvd_factorial h.pos hn, N.factorial_ne_zero⟩
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have he : (N.factorial : ℝ) = ∏ p ∈ N.factorial.primeFactors,
      (p : ℝ) ^ N.factorial.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization N.factorial_ne_zero
  have h := log_le_log hf (by exact_mod_cast Nat.factorial_le_pow N :
    (N.factorial : ℝ) ≤ (N : ℝ) ^ N)
  rw [he, log_prod (fun p hp => pow_ne_zero _ (by
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)), log_pow] at h
  simp only [log_pow] at h
  exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg
    (Nat.cast_nonneg _) (log_natCast_nonneg p))).trans h

private theorem log_weight (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ N.primesLE, log p / (p : ℝ)) ≤ log N + log 4 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum, mul_add]
  have ht := Chebyshev.theta_le_log4_mul_x (x := N) (by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log, mul_comm] at ht
  refine le_trans ?_ (add_le_add (factorial_sum N) ht)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h := (Nat.mem_primesLE.mp hp).2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast h.pos
  have h1 : N / p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial h (show Nat.log p N < Nat.log p N + 2 by omega)]
    simpa using single_le_sum (f := fun i => N / p ^ i) (s := Ico 1 (Nat.log p N + 2))
      (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl, by omega⟩ : 1 ∈ Ico 1 (Nat.log p N + 2))
  have h2 : (N : ℝ) / p ≤ ↑(N.factorial.factorization p) + 1 := by
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ N h.pos).le.trans
      (Nat.mul_le_mul_left p (Nat.add_le_add_right h1 1))
  linarith [show (N : ℝ) * (log p / p) = N / (p : ℝ) * log p by ring,
    mul_le_mul_of_nonneg_right h2 (log_natCast_nonneg p)]

private theorem shift_term {p : ℕ} (hp : p.Prime) {α y : ℝ} (hα : 0 < α)
    (hy : 0 ≤ y) (hy' : y ≤ 1.34) :
    y / p ≤ weight (α / 2) p * y + 1.34 * (α / 2) * (log p / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  rw [weight, ArithmeticFunction.vonMangoldt_apply_prime hp, div_self hl.ne',
    rpow_add hp0, rpow_one, rpow_def_of_pos hp0, one_div, mul_inv, ← exp_neg]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-(log p * (α / 2)))) hy
  have hh := mul_le_mul_of_nonneg_right hy' (show 0 ≤ log p * (α / 2) by positivity)
  rw [← mul_div_assoc] at he
  field_simp
  linarith

namespace PrimeCosineSum.Internal

-- Shared with `MathlibExt.NumberTheory.BurgessPolyaVinogradovCosineDoubleLog`: the change of
-- weights when the prime sum is smoothed at real part `1 + α / 2`.
public theorem sum_shift {α : ℝ} (hα : 0 < α) (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    (hF' : ∀ n, F n ≤ 1.34) {M : ℝ} (hm : HasSum (fun n => weight (α / 2) n * F n) M) :
    ∑ p ∈ (Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, F p / p ≤
      M + 1.34 * (1 + α * 1.39) / 2 := by
  let N := ⌊exp (1 / α)⌋₊
  have hN : 1 ≤ N := (Nat.one_le_floor_iff _).mpr (one_le_exp (by positivity))
  have hle : log N ≤ 1 / α := by
    have h := log_le_log (by exact_mod_cast hN : (0 : ℝ) < N) (Nat.floor_le (exp_pos _).le)
    rwa [log_exp] at h
  have he : (Iic N).filter Nat.Prime = N.primesLE := by
    ext p
    simp [Nat.mem_primesLE]
  rw [he]
  refine (sum_le_sum (s := N.primesLE) (fun p hp => shift_term (Nat.mem_primesLE.mp hp).2
    hα (hF p) (hF' p))).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add (by rw [← hm.tsum_eq]; exact hm.summable.sum_le_tsum _ (fun n _ =>
    mul_nonneg (weight_nonneg _ _) (hF n))) ?_
  have hh : (∑ p ∈ N.primesLE, log p / p) ≤ 1 / α + 1.39 := by
    linarith [log_weight N hN, log_four_eq, log_two_lt_d9]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1.34 * (α / 2))).trans
  exact le_of_eq (by field_simp)

-- Shared with the same module: the bound for `log ‖ζ(1 + α / 2)‖`.
public theorem smooth_main {α A : ℝ} (hα : 0 < α) (hA : α ≤ A) (hA' : A ≤ 1) :
    log ‖riemannZeta (↑(1 + α / 2 : ℝ))‖ ≤ log (1 / α) + log (2 + 3 * A) := by
  have hz := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re
    (s := ↑(1 + α / 2 : ℝ)) (by rw [Complex.ofReal_re]; linarith))
  have ha : 0 < A := by linarith
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log hz
  refine (real_upper (by positivity : 0 < α / 2) (by linarith)).trans ?_
  field_simp
  linarith

end PrimeCosineSum.Internal

open PrimeCosineSum.Internal

private theorem crude {k α : ℝ} (hk : 0.32 ≤ k) (hk' : k ≤ 0.34)
    (ha : 0.02 ≤ α) (ha' : α ≤ 1) (t : ℝ) :
    ∑ p ∈ (Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, |cos (t * log p) - k| / p ≤
      (1 - k) * log (1 / α) + 7.28 := by
  have hp : 0 < α := by linarith
  have hw : HasSum (weight (α / 2)) (log ‖riemannZeta (↑(1 + α / 2 : ℝ))‖) := by
    simpa using log_series (by positivity : 0 < α / 2) 0
  have hs := sum_shift hp (fun _ => 1.34) (fun _ => by norm_num) (fun _ => le_rfl)
    (hw.mul_right 1.34)
  have hl : log (1 / α) ≤ 3.92 := by
    have hm := log_le_log (by positivity : 0 < 1 / α) (by rw [div_le_iff₀ hp]; linarith :
      1 / α ≤ 2 * 5 ^ 2)
    rw [log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at hm
    linarith [log_two_lt_d9, log_five_lt_d9]
  refine le_trans (b := ∑ p ∈ (Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, (1.34 : ℝ) / p) ?_
    (hs.trans ?_)
  · exact sum_le_sum fun p _ => div_le_div_of_nonneg_right (by
      rw [abs_le]; constructor <;> linarith [cos_le_one (t * log p), neg_one_le_cos (t * log p)])
        (by positivity)
  · have h := smooth_main hp ha' le_rfl
    rw [show (2 : ℝ) + 3 * 1 = 5 by norm_num] at h
    nlinarith [log_five_lt_d9, log_nonneg (one_le_div hp |>.mpr ha')]

/-- **Explicit bound for a cosine-weighted sum over primes.** Let $K$ be a real number with
$\frac{1}{2\pi} \int_0^{2\pi} |\cos t - K| \, dt = 1 - K$ (this equation has exactly one real
solution, $K \approx 0.3286$). Then for every real $\alpha$ with $0 < \alpha \le 1$ and every real
$\tau$, $\sum_{p \le e^{1/\alpha}} |\cos(\tau \log p) - K|/p \le (1 - K) \log(1/\alpha) +
(2 + 2K) \log \log(|\tau| + 3) + 7.28$, where the sum runs over the primes $p \le e^{1/\alpha}$.

Source: Matteo Bordignon and Forrest J. Francis, *Explicit Improvements to the Burgess Bound via
Pólya--Vinogradov*, INTEGERS 24 (2024), Article A66, Lemma 7 (`integers-2024-A66-lem-7`). -/
public theorem sum_abs_cos_sub_div_primes_le {K : ℝ}
    (hK : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - K| = 1 - K)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (τ : ℝ) :
    ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, |cos (τ * log p) - K| / p ≤
      (1 - K) * log (1 / α) + (2 + 2 * K) * log (log (|τ| + 3)) + 7.28 := by
  obtain ⟨hk, hk'⟩ := shift_bounds hK
  have ht : 0 ≤ log (log (|τ| + 3)) := log_nonneg (by
    linarith [log_three_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 3)
      (by linarith [abs_nonneg τ] : 3 ≤ |τ| + 3)])
  rcases le_total 0.02 α with ha | ha
  · exact (crude hk hk' ha hα₁ τ).trans (by nlinarith)
  obtain ⟨M, hM, hle⟩ := smoothed hK (by positivity : 0 < α / 2) (by linarith) τ
  refine (sum_shift hα₀ (fun n => |cos (τ * log n) - K|) (fun _ => abs_nonneg _) ?_ hM).trans ?_
  · intro n
    rw [abs_le]
    constructor <;> linarith [cos_le_one (τ * log n), neg_one_le_cos (τ * log n)]
  · have hc : log (2 + 3 * 0.02) ≤ 0.73 := by
      have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 + 3 * 0.02) / 2)
      rw [log_div (by norm_num) (by norm_num)] at h
      linarith [log_two_lt_d9]
    have hu := (smooth_main hα₀ ha (by norm_num)).trans (add_le_add_right hc _)
    nlinarith [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1 - K)]

end MetaMathlibExt
