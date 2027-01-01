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
import MathlibExt.NumberTheory.PrimeCounting.Uniform.RemoveSmoothing

/-!
# Factorial expansion of the prime counting function

Sum over logarithms of primes, where the estimate on the normalized theta error is uniform.
At order `m`, bound the integrated remainder by a multiple of the derivative of `exp t / t^(m+1)`.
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

open ArithmeticFunction ArithmeticFunction.vonMangoldt in
/-- For every natural `m`, the error in Chebyshev's theta function at `exp T` is eventually
bounded in absolute value by a positive constant times `exp T / T^m`. -/
public theorem theta_exp_error (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |theta (exp T) - exp T| ≤ C * (exp T / T ^ m) := by
  obtain ⟨b, C, hb, _, hc, h⟩ := exists_primeClassWeight_error (B := 1) one_pos
  refine ⟨C, hc, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually h, eventually_ge_atTop 1,
    tendsto_sqrt_atTop.eventually ((isLittleO_pow_exp_pos_mul_atTop (2 * m) hb).bound one_pos)]
    with T ht hT hp
  have ht' : 0 < T := zero_lt_one.trans_le hT
  have hq := ht (q := 1) (by simpa using hT) 1 isUnit_one
  have hw (x : ℝ) : (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, primeClassWeight (1 : ZMod 1) n) = theta x := by
    rw [theta_eq_sum_Icc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [primeClassWeight]
    split_ifs with hn
    · rw [residueClass, Set.indicator_of_mem (by exact Subsingleton.elim _ _),
        vonMangoldt_apply_prime hn]
    · rfl
  rw [hw, Nat.totient_one, Nat.cast_one, div_one, log_exp, neg_mul, exp_neg] at hq
  rw [Real.norm_of_nonneg (by positivity), one_mul, Real.norm_of_nonneg (exp_pos _).le,
    pow_mul, sq_sqrt ht'.le] at hp
  rw [← div_eq_mul_inv, mul_div_assoc] at hq
  exact hq.trans (by gcongr)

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

private noncomputable def approx (m : ℕ) (t : ℝ) :=
  exp t / t * ∑ j ∈ Finset.range m, (j.factorial : ℝ) / t ^ j

private lemma deriv_scale (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => exp x / x ^ k)
      (exp t / t ^ k - k * (exp t / t ^ (k + 1))) t := by
  cases k with
  | zero => simpa using hasDerivAt_exp t
  | succ k =>
    convert (hasDerivAt_exp t).fun_div ((hasDerivAt_id' t).fun_pow (k + 1))
      (by positivity) using 1
    rw [Nat.add_sub_cancel, pow_succ _ (k + 1), pow_succ _ k]
    field_simp

private lemma deriv_approx (m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (approx m) (exp t / t - m.factorial * (exp t / t ^ (m + 1))) t := by
  induction m with
  | zero => unfold approx; simpa using hasDerivAt_const t (0 : ℝ)
  | succ m ih =>
    have e : approx (m + 1) = fun x => approx m x + m.factorial * (exp x / x ^ (m + 1)) := by
      funext x
      rw [approx, approx, Finset.sum_range_succ, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [e]
    convert ih.add ((deriv_scale (m + 1) ht).const_mul (m.factorial : ℝ)) using 1
    rw [Nat.factorial_succ]
    push_cast
    ring

private lemma integral_error (m : ℕ) {C a T : ℝ} (hc : 0 < C)
    (ha : 2 * ((m : ℝ) + 1) ≤ a) (hat : a ≤ T)
    (he : ∀ t ≥ a, |theta (exp t) - exp t| ≤ C * (exp t / t ^ (m + 1))) :
    |(∫ t in a..T, theta (exp t) / t ^ 2) -
      ((approx m T - exp T / T) - (approx m a - exp a / a))| ≤
      2 * (C + m.factorial) * (exp T / T ^ (m + 1)) := by
  let f (t : ℝ) := exp t / t ^ 2 - m.factorial * (exp t / t ^ (m + 1))
  let g (t : ℝ) := exp t / t ^ (m + 1) - ((m : ℝ) + 1) * (exp t / t ^ (m + 1 + 1))
  have hp (t : ℝ) (ht : t ∈ uIcc a T) : 0 < t := by
    rw [uIcc_of_le hat] at ht
    linarith [ht.1]
  have hf : IntervalIntegrable f volume a T := by
    apply ContinuousOn.intervalIntegrable
    unfold f
    fun_prop (disch := intros t ht; exact pow_ne_zero _ (hp t ht).ne')
  have hg : IntervalIntegrable g volume a T := by
    apply ContinuousOn.intervalIntegrable
    unfold g
    fun_prop (disch := intros t ht; exact pow_ne_zero _ (hp t ht).ne')
  have hF : (∫ t in a..T, f t) = (approx m T - exp T / T) - (approx m a - exp a / a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => approx m t - exp t / t) ?_ hf
    intro t ht
    have hd := deriv_scale 1 (hp t ht)
    simp only [pow_one, Nat.cast_one, one_mul] at hd
    convert (deriv_approx m (hp t ht)).sub hd using 1
    unfold f
    ring
  have hG : (∫ t in a..T, g t) = exp T / T ^ (m + 1) - exp a / a ^ (m + 1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => exp t / t ^ (m + 1)) ?_ hg
    intro t ht
    simpa only [g, Nat.cast_add, Nat.cast_one] using deriv_scale (m + 1) (hp t ht)
  have hi := theta_integrable (by linarith) hat
  rw [← hF, ← intervalIntegral.integral_sub hi hf]
  refine (intervalIntegral.abs_integral_le_integral_abs hat).trans ?_
  apply le_trans (intervalIntegral.integral_mono_on hat (hi.sub hf).abs
    (hg.const_mul (2 * (C + m.factorial))) ?_)
  · rw [intervalIntegral.integral_const_mul, hG]
    have : 0 < a := by linarith
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  intro t ht
  have ht2 := ha.trans ht.1
  have ht0 : 0 < t := by linarith
  have h1 : |theta (exp t) - exp t| / t ^ 2 ≤ C * (exp t / t ^ (m + 1)) :=
    (div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith))).trans (he t ht.1)
  have h2 : ((m : ℝ) + 1) * (exp t / t ^ (m + 1 + 1)) ≤ exp t / t ^ (m + 1) / 2 := by
    rw [pow_succ t (m + 1)]
    field_simp
    linarith
  change |theta (exp t) / t ^ 2 - f t| ≤ 2 * (C + m.factorial) * g t
  rw [show theta (exp t) / t ^ 2 - f t = (theta (exp t) - exp t) / t ^ 2 +
      m.factorial * (exp t / t ^ (m + 1)) by unfold f; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ (m.factorial : ℝ) * (exp t / t ^ (m + 1)))]
  unfold g
  linarith only [h1, mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ C + (m.factorial : ℝ))]

end PrimeCounting

open PrimeCounting in
/-- At any natural order `m` and all sufficiently large real `T`, the number of primes up to
`exp T` differs from `(exp T / T) ∑ j! / T^j` (sum over `j < m`) by at most a positive constant
depending on `m` times `exp T / T^(m+1)`. -/
public theorem primeCounting_factorial_estimate (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |(Nat.primeCounting ⌊exp T⌋₊ : ℝ) -
      exp T / T * ∑ j ∈ Finset.range m, (j.factorial : ℝ) / T ^ j| ≤
      C * (exp T / T ^ (m + 1)) := by
  obtain ⟨C, hc, h⟩ := theta_exp_error (m + 1)
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 * ((m : ℝ) + 1))).and h)
  have ha2 := (ha a le_rfl).1
  let K := (∫ t in (1 / 2 : ℝ)..a, theta (exp t) / t ^ 2) - (approx m a - exp a / a)
  refine ⟨C + 2 * (C + m.factorial) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop a,
    (tendsto_exp_div_pow_atTop (m + 1)).eventually_ge_atTop |K|] with T hT hk
  have ht : 0 < T := by linarith
  have h1 : |(theta (exp T) - exp T) / T| ≤ C * (exp T / T ^ (m + 1)) := by
    rw [abs_div, abs_of_pos ht]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans (ha T hT).2
  have h2 := integral_error m hc ha2 hT fun t ht => (ha t ht).2
  change |(Nat.primeCounting ⌊exp T⌋₊ : ℝ) - approx m T| ≤ _
  rw [count_partial (by linarith), ← intervalIntegral.integral_add_adjacent_intervals
    (theta_integrable (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ a))
    (theta_integrable (by linarith) hT)]
  dsimp only [K] at hk
  rw [sub_div] at h1
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2, abs_le.mp hk]

/-- There exists a real constant `C > 0` such that for all sufficiently large real `T`,
the number of primes at most `exp T` differs from `exp T * (1/T + 1/T²)` by at most
`C * exp T / T³`. -/
public theorem primeCounting_two_terms : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |(Nat.primeCounting ⌊exp T⌋₊ : ℝ) - exp T * (1 / T + 1 / T ^ 2)| ≤
      C * (exp T / T ^ 3) := by
  obtain ⟨C, hc, h⟩ := primeCounting_factorial_estimate 2
  refine ⟨C, hc, ?_⟩
  filter_upwards [h] with T ht
  simpa [Finset.sum_range_succ, div_eq_mul_inv, pow_two, mul_add, mul_assoc] using ht

end MetaMathlibExt
