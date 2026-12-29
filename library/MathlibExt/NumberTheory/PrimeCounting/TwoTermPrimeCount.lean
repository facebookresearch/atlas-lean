/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.NumberTheory.PrimeCounting.ThetaLogPower

/-!
# Two terms of the prime counting function

Sum over logarithms of primes, where the estimate on the normalized theta error is uniform.
The error in the second term is controlled by a multiple of the derivative of `exp t / t³`.
-/

open Set Filter MeasureTheory Real Chebyshev

namespace MetaMathlibExt

/-- Let `s ≤ H` be real with `s < log 2`. For `a : ℕ → ℝ`, let `A(t)` be the sum of `a p`
over primes `p ≤ exp t`. Suppose `g g' : ℝ → ℝ` satisfy `HasDerivAt g (g' t) t` at every
`t ∈ [s,H]` and `g'` is continuous on that interval. Then the sum of `a p * g (log p)`
over primes `p ≤ exp H` equals `A(H) g(H)` minus the integral of `A(t) g'(t)` from `s` to `H`. -/
public theorem sum_primes_log_partial (a : ℕ → ℝ) {s H : ℝ} (hs : s < log 2) (hle : s ≤ H)
    {g g' : ℝ → ℝ} (hd : ∀ t ∈ Icc s H, HasDerivAt g (g' t) t) (hc : ContinuousOn g' (Icc s H)) :
    (∑ p ∈ Nat.primesLE ⌊exp H⌋₊, a p * g (log p)) =
      (∑ p ∈ Nat.primesLE ⌊exp H⌋₊, a p) * g H -
        ∫ t in s..H, (∑ p ∈ Nat.primesLE ⌊exp t⌋₊, a p) * g' t := by
  let S := Nat.primesLE ⌊exp H⌋₊
  let f (p : ℕ) := (Ici (log p)).indicator (fun t => a p * g' t)
  have hm (p : ℕ) (hp : p ∈ S) : s < log p ∧ log p ≤ H := by
    obtain ⟨h, hpr⟩ := Nat.mem_primesLE.mp hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    exact ⟨hs.trans_le (log_le_log (by norm_num) h2),
      (log_le_iff_le_exp (by linarith)).mpr ((Nat.le_floor_iff (exp_pos _).le).mp h)⟩
  have hsum (t : ℝ) (ht : t ∈ uIcc s H) :
      (∑ p ∈ Nat.primesLE ⌊exp t⌋₊, a p) * g' t = ∑ p ∈ S, f p t := by
    rw [uIcc_of_le hle] at ht
    have he : Nat.primesLE ⌊exp t⌋₊ = S.filter (fun p : ℕ => log p ≤ t) := by
      ext p
      simp only [S, Nat.mem_primesLE, Finset.mem_filter, Nat.le_floor_iff (exp_pos _).le]
      constructor
      · rintro ⟨h, hp⟩
        exact ⟨⟨h.trans (exp_le_exp.mpr ht.2), hp⟩,
          (log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr h⟩
      · rintro ⟨⟨_, hp⟩, h⟩
        exact ⟨(log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp h, hp⟩
    rw [he, Finset.sum_mul, Finset.sum_filter]
    simp only [f, indicator_apply, mem_Ici]
  have hint (p : ℕ) (_ : p ∈ S) : IntervalIntegrable (f p) volume s H := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    exact ((hc.const_mul _).integrableOn_Icc).indicator measurableSet_Ici
  rw [intervalIntegral.integral_congr hsum, intervalIntegral.integral_finsetSum hint,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hlo, hhi⟩ := hm p hp
  have he : Ioc s H ∩ Ici (log p) = Icc (log p) H := by
    ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]; grind
  have sub : Icc (log p) H ⊆ Icc s H := Icc_subset_Icc_left hlo.le
  unfold f
  rw [intervalIntegral.integral_of_le hle, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, inter_comm, he, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hhi, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (fun t ht => hd t
      (sub (by rwa [uIcc_of_le hhi] at ht))) ((hc.mono sub).intervalIntegrable_of_Icc hhi)]
  ring

namespace PrimeCounting

private lemma count_partial {T : ℝ} (ht : 1 / 2 ≤ T) :
    (Nat.primeCounting ⌊exp T⌋₊ : ℝ) = theta (exp T) / T +
      ∫ t in (1 / 2 : ℝ)..T, theta (exp t) / t ^ 2 := by
  have hp (t : ℝ) (h : t ∈ Icc (1 / 2) T) : t ≠ 0 := by linarith [h.1]
  have h := sum_primes_log_partial (fun p => log p) (by linarith [log_two_gt_d9]) ht
    (g := fun t => t⁻¹) (g' := fun t => -1 / t ^ 2)
    (fun t h => (hasDerivAt_id' t).fun_inv (hp t h))
    (continuousOn_const.div (continuousOn_id.pow 2) fun t h => pow_ne_zero _ (hp t h))
  have he : (∑ p ∈ Nat.primesLE ⌊exp T⌋₊, log p * (log p)⁻¹) =
      (Nat.primeCounting ⌊exp T⌋₊ : ℝ) := by
    trans ∑ _p ∈ Nat.primesLE ⌊exp T⌋₊, (1 : ℝ)
    · apply Finset.sum_congr rfl
      exact fun p hp => mul_inv_cancel₀ (log_pos (by
        exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt)).ne'
    · simp [Nat.primesLE_card_eq_primeCounting]
  rw [← he, h]
  simp only [← theta_eq_sum_primesLE, neg_div, mul_neg, intervalIntegral.integral_neg,
    sub_neg_eq_add, one_div]
  simp only [div_eq_mul_inv]

private lemma theta_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => theta (exp t) / t ^ 2) volume a b := by
  simp only [div_eq_mul_inv]
  refine (theta_mono.comp exp_monotone).intervalIntegrable.mul_continuousOn ?_
  rw [uIcc_of_le hab]
  exact (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne'

private lemma integral_error {C a T : ℝ} (hc : 0 < C) (ha : 6 ≤ a) (hat : a ≤ T)
    (he : ∀ t ≥ a, |theta (exp t) - exp t| ≤ C * (exp t / t ^ 3)) :
    |(∫ t in a..T, theta (exp t) / t ^ 2) - (exp T / T ^ 2 - exp a / a ^ 2)| ≤
      (2 * C + 4) * (exp T / T ^ 3) := by
  let f (t : ℝ) := exp t / t ^ 2 - 2 * (exp t / t ^ 3)
  let g (t : ℝ) := exp t / t ^ 3 - 3 * (exp t / t ^ 4)
  have hp (t : ℝ) (ht : t ∈ uIcc a T) : 0 < t := by
    rw [uIcc_of_le hat] at ht; linarith [ht.1]
  have hf : IntervalIntegrable f volume a T := by
    apply ContinuousOn.intervalIntegrable
    unfold f; fun_prop (disch := intros t ht; exact pow_ne_zero _ (hp t ht).ne')
  have hg : IntervalIntegrable g volume a T := by
    apply ContinuousOn.intervalIntegrable
    unfold g; fun_prop (disch := intros t ht; exact pow_ne_zero _ (hp t ht).ne')
  have hF : (∫ t in a..T, f t) = exp T / T ^ 2 - exp a / a ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => exp t / t ^ 2) ?_ hf
    intro t ht
    have ht' := hp t ht
    convert (hasDerivAt_exp t).fun_div ((hasDerivAt_id' t).pow 2) (by
      simpa only [Pi.pow_apply] using pow_ne_zero 2 ht'.ne') using 1
    unfold f; simp only [Pi.pow_apply]; push_cast; field_simp
  have hG : (∫ t in a..T, g t) = exp T / T ^ 3 - exp a / a ^ 3 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => exp t / t ^ 3) ?_ hg
    intro t ht
    have ht' := hp t ht
    convert (hasDerivAt_exp t).fun_div ((hasDerivAt_id' t).pow 3) (by
      simpa only [Pi.pow_apply] using pow_ne_zero 3 ht'.ne') using 1
    unfold g; simp only [Pi.pow_apply]; push_cast; field_simp
  have hi := theta_integrable (by linarith) hat
  rw [← hF, ← intervalIntegral.integral_sub hi hf]
  refine (intervalIntegral.abs_integral_le_integral_abs hat).trans ?_
  apply le_trans (intervalIntegral.integral_mono_on hat (hi.sub hf).abs
    (hg.const_mul (2 * C + 4)) ?_)
  · rw [intervalIntegral.integral_const_mul, hG]
    have : 0 < a := by linarith
    gcongr; exact sub_le_self _ (by positivity)
  intro t ht
  have ht6 := ha.trans ht.1
  have ht0 : 0 < t := by linarith
  have h1 : |theta (exp t) - exp t| / t ^ 2 ≤ C * (exp t / t ^ 3) :=
    (div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith))).trans (he t ht.1)
  have h2 : 3 * (exp t / t ^ 4) ≤ exp t / t ^ 3 / 2 := by field_simp; linarith
  change |theta (exp t) / t ^ 2 - f t| ≤ (2 * C + 4) * g t
  rw [show theta (exp t) / t ^ 2 - f t = (theta (exp t) - exp t) / t ^ 2 +
      2 * (exp t / t ^ 3) by unfold f; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 2),
    abs_of_pos (by positivity : 0 < 2 * (exp t / t ^ 3))]
  unfold g
  linarith [mul_le_mul_of_nonneg_left h2 hc.le]

end PrimeCounting

/-- There exists a real constant `C > 0` such that for all sufficiently large real `T`,
the number of primes at most `exp T` differs from `exp T * (1/T + 1/T²)` by at most
`C * exp T / T³`. -/
public theorem primeCounting_two_terms : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |(Nat.primeCounting ⌊exp T⌋₊ : ℝ) - exp T * (1 / T + 1 / T ^ 2)| ≤
      C * (exp T / T ^ 3) := by
  obtain ⟨C, hc, h⟩ := ThetaEstimate.normalizedThetaError_bound
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (6 : ℝ)).and h)
  have ha6 := (ha a le_rfl).1
  have he (t : ℝ) (ht : a ≤ t) : |theta (exp t) - exp t| ≤ C * (exp t / t ^ 3) := by
    have hh := (ha t ht).2
    rw [normalizedThetaError, exp_neg, ← div_eq_mul_inv, div_sub_one (exp_pos _).ne',
      abs_div, abs_of_pos (exp_pos _), div_le_iff₀ (exp_pos _)] at hh
    exact hh.trans_eq (by ring)
  let K := (∫ t in (1 / 2 : ℝ)..a, theta (exp t) / t ^ 2) - exp a / a ^ 2
  refine ⟨3 * C + 5, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop a, (tendsto_exp_div_pow_atTop 3).eventually_ge_atTop |K|]
    with T hT hk
  have ht : 0 < T := by linarith
  have h1 : |(theta (exp T) - exp T) / T| ≤ C * (exp T / T ^ 3) := by
    rw [abs_div, abs_of_pos ht]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans (he T hT)
  have h2 := PrimeCounting.integral_error hc ha6 hT he
  rw [PrimeCounting.count_partial (by linarith), ← intervalIntegral.integral_add_adjacent_intervals
    (PrimeCounting.theta_integrable (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ a))
    (PrimeCounting.theta_integrable (by linarith) hT)]
  dsimp only [K] at hk
  simp only [div_eq_mul_inv] at h1 h2 hk ⊢
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h1, abs_le.mp h2, abs_le.mp hk]

end MetaMathlibExt
