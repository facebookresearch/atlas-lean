/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Chebyshev
import MathlibExt.NumberTheory.PrimeCounting.ThetaLogLog
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import MathlibExt.NumberTheory.PrimeCounting.TwoTermPrimeCount
import MathlibExt.NumberTheory.PrimeCounting.MertensSecondTheorem
import MathlibExt.Analysis.LaplaceTransform.NewmanTauberian
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two prime sums in logarithmic coordinates

The constant term of the weighted prime sum comes from evaluating the continued Laplace
transform at zero. The reciprocal sum then follows by partial summation.
-/

open Filter MeasureTheory Set Chebyshev Nat.Primes Real Topology

namespace MetaMathlibExt.PrimeCounting

private lemma correction : logDirichletCorrection 1 =
    ((∑' p : Nat.Primes, log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) : ℝ) : ℂ) := by
  let f (p : ℕ) := log p / ((p : ℝ) * (p - 1 : ℝ))
  have hf : Summable f := by
    have h := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
    apply h.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 2,
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
        tendsto_natCast_atTop_atTop).bound zero_lt_one] with n hn hl
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0 : ℝ) < n := by linarith
    simp only [Function.comp_apply, one_mul, Real.norm_of_nonneg (log_natCast_nonneg _),
      Real.norm_of_nonneg (rpow_nonneg hp.le _)] at hl
    have h1 : (0 : ℝ) < n - 1 := by linarith
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (n * ((n : ℝ) / 2)) := by gcongr; linarith
      _ = _ := by
        rw [show (n : ℝ) * (n / 2 : ℝ) = (n : ℝ) ^ 2 / 2 by ring, ← Real.rpow_two,
          show ((n : ℝ) ^ (2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) by
            rw [← Real.rpow_add hp]; norm_num]
        field_simp
  let F (x : Nat.Primes × ℕ) := log (x.1 : ℕ) / ((x.1 : ℕ) : ℝ) ^ (x.2 + 2)
  have hF (p : Nat.Primes) : HasSum (fun k => F (p, k)) (f p) := by
    have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
    have h0 : (0 : ℝ) < (p : ℕ) := by linarith
    have h1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    have h := (hasSum_geometric_of_lt_one (inv_nonneg.mpr h0.le)
      (inv_lt_one_of_one_lt₀ hp)).mul_left
      (log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2)
    convert h using 1
    · ext k; simp only [F, pow_add, inv_pow]; ring
    · unfold f; field_simp
  have hsum : Summable F := by
    apply (summable_prod_of_nonneg (fun x => by unfold F; positivity)).mpr
    refine ⟨fun p => (hF p).summable, ?_⟩
    simp_rw [(hF _).tsum_eq]
    exact hf.subtype Nat.Prime
  have he : logDirichletCorrection 1 = ((∑' x, F x : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold logDirichletCorrection
    exact tsum_congr fun x => by simp [F, logDirichletCorrectionTerm]
  rw [he, hsum.tsum_prod]
  simp_rw [(hF _).tsum_eq]
  rfl

private noncomputable abbrev mass (t : ℝ) :=
  ∑ p ∈ Nat.primesLE ⌊exp t⌋₊, log p / p

private noncomputable abbrev offset := -eulerMascheroniConstant -
  ∑' p : Nat.Primes, log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))

private noncomputable def err (t : ℝ) := mass t - (t + offset)

private lemma err_integrable (a b : ℝ) : IntervalIntegrable err volume a b := by
  have hm : Monotone mass := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr h))) (fun _ _ _ => by positivity)
  exact hm.intervalIntegrable.sub (Continuous.intervalIntegrable (by fun_prop) _ _)

private lemma err_eq {T : ℝ} (hT : 0 ≤ T) : err T = normalizedThetaError T +
    ((∫ t in (0 : ℝ)..T, normalizedThetaError t) - (normalizedThetaErrorContinuation 0).re) := by
  have h := sum_primes_log_partial (fun p => log p) (log_pos (by norm_num)) hT
    (g := fun t => exp (-t)) (g' := fun t => -exp (-t))
    (fun t _ => by simpa using (hasDerivAt_id' t).neg.exp) (by fun_prop)
  have ht : (∑ p ∈ Nat.primesLE ⌊exp T⌋₊, log p * exp (-log p)) = mass T := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [exp_neg, exp_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos), div_eq_mul_inv]
  simp only [ht, ← theta_eq_sum_primesLE, mul_neg, intervalIntegral.integral_neg,
    sub_neg_eq_add] at h
  have ha : (∫ t in (0 : ℝ)..T, theta (exp t) * exp (-t)) =
      (∫ t in (0 : ℝ)..T, normalizedThetaError t) + T := by
    have hi := intervalIntegral.integral_add (ThetaEstimate.integrableH 0 T)
      (intervalIntegrable_const (c := (1 : ℝ)))
    simpa only [normalizedThetaError, sub_add_cancel, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_one] using hi
  have hb : (normalizedThetaErrorContinuation 0).re = offset - 1 := by
    simp [normalizedThetaErrorContinuation, shiftedLogDirichletContinuation,
      logDirichletContinuation, deriv_riemannZeta₁_one, correction, offset]
  rw [err, h, ha, hb, normalizedThetaError]; ring

private lemma limit : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, normalizedThetaError t)
    atTop (𝓝 (normalizedThetaErrorContinuation 0).re) := by
  have h := newman_tauberian (fun t => (normalizedThetaError t : ℂ)) (log 4 + 1)
    (Complex.measurable_ofReal.comp measurable_normalizedThetaError).aestronglyMeasurable
    (by positivity) (fun t _ => by simpa using abs_normalizedThetaError_le t)
    normalizedThetaErrorContinuation normalizedThetaErrorContinuation_analyticOn
    hasLaplace_normalizedThetaError
  simpa only [Function.comp_def, intervalIntegral.integral_ofReal, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp h

private lemma bound_integral {f : ℝ → ℝ} {C a b : ℝ} (hc : 0 < C) (ha : 0 < a) (hab : a ≤ b)
    (hi : IntervalIntegrable f volume a b) (hf : ∀ t ∈ Icc a b, |f t| ≤ C / t ^ 3) :
    |∫ t in a..b, f t| ≤ C / a ^ 2 := by
  have hp (t : ℝ) (ht : t ∈ uIcc a b) : 0 < t := by
    rw [uIcc_of_le hab] at ht; exact ha.trans_le ht.1
  have hint : IntervalIntegrable (fun t => C / t ^ 3) volume a b :=
    (continuousOn_const.div (continuousOn_id.pow 3) (fun t ht =>
      pow_ne_zero _ (hp t ht).ne')).intervalIntegrable
  have he : (∫ t in a..b, C / t ^ 3) = -C / 2 / b ^ 2 - -C / 2 / a ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -C / 2 / t ^ 2) _ hint
    intro t ht
    have ht' := hp t ht
    convert (hasDerivAt_const t (-C / 2)).fun_div ((hasDerivAt_id' t).fun_pow 2)
      (by positivity) using 1
    push_cast; field_simp; ring
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab hi.abs hint hf).trans ?_)
  rw [he]
  have hb := ha.trans_le hab
  simp only [div_eq_mul_inv]
  linarith [show 0 ≤ C * (b ^ 2)⁻¹ by positivity, show 0 ≤ C * (a ^ 2)⁻¹ by positivity]

private lemma bound_tail (n : ℕ) {f : ℝ → ℝ} {C a b : ℝ} (hc : 0 < C) (ha : 1 ≤ a) (hab : a ≤ b)
    (hi : IntervalIntegrable f volume a b)
    (hf : ∀ t ∈ Icc a b, |f t| ≤ C / t ^ (n + 3)) :
    |∫ t in a..b, f t| ≤ C / a ^ n := by
  have hp := zero_lt_one.trans_le ha
  refine le_trans (bound_integral (C := C / a ^ n) (by positivity) hp hab hi ?_)
    (div_le_self (by positivity) (one_le_pow₀ ha))
  intro t ht
  rw [show C / a ^ n / t ^ 3 = C / (a ^ n * t ^ 3) by ring]
  refine (hf t ht).trans ?_
  rw [pow_add]
  have ht0 := hp.trans_le ht.1
  gcongr
  exact ht.1

private lemma err_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, |err T| ≤ C / T ^ n := by
  obtain ⟨C, hc, h⟩ := theta_exp_error (n + 3)
  obtain ⟨N, hn⟩ := eventually_atTop.1 h
  have he (t : ℝ) (ht : N ≤ t) : |normalizedThetaError t| ≤ C / t ^ (n + 3) := by
    rw [normalizedThetaError, exp_neg, ← div_eq_mul_inv, div_sub_one (exp_pos _).ne',
      abs_div, abs_of_pos (exp_pos _), div_le_iff₀ (exp_pos _)]
    exact (hn t ht).trans_eq (by ring)
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with T hN ht
  have hp : 0 < T := by linarith
  rw [err_eq hp.le]
  refine (abs_add_le _ _).trans ?_
  rw [show 2 * C / T ^ n = C / T ^ n + C / T ^ n by ring]
  refine add_le_add ((he T hN).trans (by gcongr; omega)) ?_
  rw [abs_sub_comm]
  apply le_of_tendsto (limit.sub_const _).abs
  filter_upwards [eventually_ge_atTop T] with U hu
  rw [intervalIntegral.integral_interval_sub_left (ThetaEstimate.integrableH 0 U)
    (ThetaEstimate.integrableH 0 T)]
  exact bound_tail n hc ht hu (ThetaEstimate.integrableH _ _) fun t h => he t (hN.trans h.1)

private lemma formula {s H : ℝ} (hs : s < log 2) (hle : s ≤ H)
    {g g' G : ℝ → ℝ} (hd : ∀ t ∈ Icc s H, HasDerivAt g (g' t) t)
    (hc : ContinuousOn g' (Icc s H)) (hG : ∀ t ∈ Icc s H, HasDerivAt G (g t) t) :
    (∑ p ∈ Nat.primesLE ⌊exp H⌋₊, log p / p * g (log p)) =
      G H - G s + (s + offset) * g s + err H * g H - ∫ t in s..H, err t * g' t := by
  have hc' : ContinuousOn g' (uIcc s H) := by rwa [uIcc_of_le hle]
  have hi := (err_integrable s H).mul_continuousOn hc'
  have hj : IntervalIntegrable (fun t => (t + offset) * g' t) volume s H :=
    (hc'.intervalIntegrable).continuousOn_mul (by fun_prop)
  have he : (∫ t in s..H, (t + offset) * g' t) =
      ((H + offset) * g H - G H) - ((s + offset) * g s - G s) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (t + offset) * g t - G t) ?_ hj
    intro t ht
    rw [uIcc_of_le hle] at ht
    convert (((hasDerivAt_id' t).add_const offset).mul (hd t ht)).sub (hG t ht) using 1
    ring
  have e : (∫ t in s..H, mass t * g' t) =
      (∫ t in s..H, (t + offset) * g' t) + ∫ t in s..H, err t * g' t := by
    rw [← intervalIntegral.integral_add hj hi]
    exact intervalIntegral.integral_congr fun t _ => by unfold err; ring
  rw [sum_primes_log_partial _ hs hle hd hc, e, he]
  unfold err mass; ring

private noncomputable abbrev recip (t : ℝ) :=
  ∑ p ∈ Nat.primesLE ⌊exp t⌋₊, (1 : ℝ) / p

private noncomputable def tail (t : ℝ) := err t * (-1 / t ^ 2)

private lemma tail_int {t : ℝ} (ht : 1 / 2 ≤ t) : IntervalIntegrable tail volume (1 / 2) t := by
  apply (err_integrable _ _).mul_continuousOn
  rw [uIcc_of_le ht]
  exact continuousOn_const.div (continuousOn_id.pow 2) fun u hu =>
    pow_ne_zero _ (by linarith [hu.1])

private lemma recip_eq {H : ℝ} (hh : 1 / 2 ≤ H) :
    recip H - log H = (1 / 2 + offset) * (1 / 2 : ℝ)⁻¹ - log (1 / 2) +
      err H / H - ∫ t in (1 / 2 : ℝ)..H, tail t := by
  have hp (t : ℝ) (ht : t ∈ Icc (1 / 2) H) : t ≠ 0 := by linarith [ht.1]
  have h := formula (by linarith [log_two_gt_d9]) hh
    (g := fun t => t⁻¹) (g' := fun t => -1 / t ^ 2) (G := log)
    (fun t ht => (hasDerivAt_id' t).fun_inv (hp t ht))
    (continuousOn_const.div (continuousOn_id.pow 2) fun t ht => pow_ne_zero _ (hp t ht))
    (fun t ht => hasDerivAt_log (hp t ht))
  have e : recip H = ∑ p ∈ Nat.primesLE ⌊exp H⌋₊, log p / p * (log p)⁻¹ := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hl := (log_pos (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt :
      (1 : ℝ) < p)).ne'
    field_simp
  rw [e, h]; unfold tail; ring

private lemma recip_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |recip T - log T - meisselMertensConstant| ≤ C / T ^ k := by
  obtain ⟨C, hc, h⟩ := err_bound (k + 3)
  obtain ⟨N, hn⟩ := eventually_atTop.1 h
  refine ⟨3 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with T hN ht
  have hp : 0 < T := by linarith
  apply le_of_tendsto ((tendsto_const_nhds (x := recip T - log T)).sub
    tendsto_sum_primesLE_one_div_sub_log_log).abs
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop T,
    eventually_gt_atTop 0] with n hU hn'
  let U := log n
  change T ≤ U at hU
  have e : n.primesLE = Nat.primesLE ⌊exp U⌋₊ := by
    rw [show exp U = n by exact exp_log (by positivity), Nat.floor_natCast]
  rw [e]
  change |recip T - log T - (recip U - log U)| ≤ _
  have ht' : 1 / 2 ≤ T := by linarith
  have hu' := ht'.trans hU
  have hi := (tail_int hu').symm.trans (tail_int ht')
  have htail := bound_tail k hc ht hU hi.symm (fun t h => by
    have h1 := ht.trans h.1
    have h2 : 0 < t := hp.trans_le h.1
    rw [tail, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < t ^ 2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ h1) |>.trans_eq one_div_one)).trans (hn t (hN.trans h.1)))
  have he (t : ℝ) (h : T ≤ t) : |err t / t| ≤ C / T ^ k := by
    rw [abs_div, abs_of_pos (hp.trans_le h)]
    exact (div_le_self (abs_nonneg _) (ht.trans h)).trans
      ((hn _ (hN.trans h)).trans (div_le_div_of_nonneg_left hc.le (by positivity)
        ((pow_le_pow_left₀ hp.le h k).trans (pow_le_pow_right₀ (ht.trans h) (by omega)))))
  rw [← intervalIntegral.integral_interval_sub_left (tail_int hu') (tail_int ht')] at htail
  rw [recip_eq ht', recip_eq hu', abs_le, show 3 * C / T ^ k = 3 * (C / T ^ k) by ring]
  constructor <;> linarith [abs_le.mp htail, abs_le.mp (he T le_rfl), abs_le.mp (he U hU)]

private noncomputable def moment (i : ℕ) (t : ℝ) := err t * t ^ i

private lemma moment_int (i : ℕ) (a b : ℝ) : IntervalIntegrable (moment i) volume a b :=
  (err_integrable a b).mul_continuousOn (continuousOn_id.pow i)

private lemma moment_decay (i n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
    |moment i t| ≤ C / t ^ n := by
  obtain ⟨C, hc, h⟩ := err_bound (n + i)
  refine ⟨C, hc, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with t he ht
  rw [moment, abs_mul, abs_of_pos (pow_pos ht i)]
  rw [pow_add] at he
  exact (mul_le_mul_of_nonneg_right he (pow_nonneg ht.le i)).trans_eq (by field_simp)

private lemma moment_bound (i : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℝ in atTop,
    (∫ t in (0 : ℝ)..H, |moment i t|) ≤ D := by
  obtain ⟨C, hc, h⟩ := moment_decay i 2
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℝ)).and h)
  have hp : 0 < a := zero_lt_one.trans_le (ha a le_rfl).1
  refine ⟨|(∫ t in (0 : ℝ)..a, |moment i t|)| + C / a, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop a] with H hH
  have ht (t : ℝ) (ht : t ∈ uIcc a H) : 0 < t := by
    rw [uIcc_of_le hH] at ht; exact hp.trans_le ht.1
  have hi : IntervalIntegrable (fun t => C / t ^ 2) volume a H :=
    (continuousOn_const.div (continuousOn_id.pow 2) (fun t h =>
      pow_ne_zero _ (ht t h).ne')).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (moment_int i 0 a).abs
    (moment_int i a H).abs]
  refine add_le_add (le_abs_self _) ((intervalIntegral.integral_mono_on hH
    (moment_int i a H).abs hi (fun t h => (ha t h.1).2)).trans ?_)
  have he : (∫ t in a..H, C / t ^ 2) = -C / H - -C / a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -C / t) _ hi
    intro t h
    convert (hasDerivAt_const t (-C)).fun_div (hasDerivAt_id' t) (ht t h).ne' using 1
    ring
  rw [he, neg_div, neg_div, sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (div_nonneg hc.le (hp.le.trans hH)))

private lemma moment_limit (i n : ℕ) : ∃ L C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
    |(∫ t in (0 : ℝ)..H, moment i t) - L| ≤ C / H ^ n := by
  obtain ⟨D, _, hd⟩ := moment_bound i
  have hi : IntegrableOn (moment i) (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded D 0
      (fun b => (moment_int i 0 b).1) tendsto_id
    simpa only [Real.norm_eq_abs, id] using hd
  have hl := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  obtain ⟨C, hc, h⟩ := moment_decay i (n + 3)
  obtain ⟨N, hn⟩ := eventually_atTop.1 h
  refine ⟨∫ t in Ioi (0 : ℝ), moment i t, C, hc, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with H hN hH
  rw [abs_sub_comm]
  apply le_of_tendsto (hl.sub_const _).abs
  filter_upwards [eventually_ge_atTop H] with U hu
  rw [id, intervalIntegral.integral_interval_sub_left (moment_int i 0 U) (moment_int i 0 H)]
  exact bound_tail n hc hH hu (moment_int i H U) fun t ht => hn t (hN.trans ht.1)

/-- There exists a real constant `C > 0` such that for all sufficiently large real `H`,
the sum of `1/p` over primes `p ≤ exp H` differs from `log H` plus the Meissel–Mertens
constant by at most `C / H²`. -/
public theorem reciprocal_estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
    |(∑ p ∈ Nat.primesLE ⌊exp H⌋₊, (1 : ℝ) / p) - log H - meisselMertensConstant| ≤ C / H ^ 2 :=
  recip_bound 2

/-- There exists a real constant `C > 0` such that for all sufficiently large real `H` the
following estimate holds uniformly in `g g' G : ℝ → ℝ` and real `K ≥ 0`. Suppose that at every
point of `[0,H]`, including the endpoints, `g` has derivative `g'` and `G` has derivative `g`.
Assume `g'` is continuous on this interval and satisfies `|g'| ≤ K` there. Then the sum of
`g(log p) log p / p` over primes `p ≤ exp H` differs from `G(H) − G(0) + b g(0)` by at most
`C (|g(H)| / H² + K)`. Here `b = −γ − ∑ₚ log p / (p (p−1))`, where `γ` is the Euler–Mascheroni
constant. -/
public theorem weighted_estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
    ∀ (g g' G : ℝ → ℝ) (K : ℝ), 0 ≤ K →
    (∀ t ∈ Icc 0 H, HasDerivAt g (g' t) t) → ContinuousOn g' (Icc 0 H) →
    (∀ t ∈ Icc 0 H, HasDerivAt G (g t) t) → (∀ t ∈ Icc 0 H, |g' t| ≤ K) →
    |(∑ p ∈ Nat.primesLE ⌊exp H⌋₊, log p / p * g (log p)) -
      (G H - G 0 + (-eulerMascheroniConstant -
        ∑' p : Nat.Primes, log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))) * g 0)| ≤
      C * (|g H| / H ^ 2 + K) := by
  obtain ⟨A, ha, he⟩ := err_bound 2
  obtain ⟨D, hd, hi⟩ := moment_bound 0
  simp only [moment, pow_zero, mul_one] at hi
  refine ⟨max A D, lt_max_of_lt_left ha, ?_⟩
  filter_upwards [he, hi, eventually_gt_atTop 0] with H hH hI hp g g' G K hk hg hc hG hK
  have hj := (err_integrable 0 H).mul_continuousOn (by rwa [uIcc_of_le hp.le] :
    ContinuousOn g' (uIcc 0 H))
  have hb : |∫ t in (0 : ℝ)..H, err t * g' t| ≤ D * K := by
    refine (intervalIntegral.abs_integral_le_integral_abs hp.le).trans ?_
    refine (intervalIntegral.integral_mono_on hp.le hj.abs
      ((err_integrable 0 H).abs.mul_const K) (fun t ht => ?_)).trans ?_
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK t ht) (abs_nonneg _)
    · rw [intervalIntegral.integral_mul_const]; gcongr
  rw [formula (log_pos (by norm_num)) hp.le hg hc hG, zero_add]
  change |G H - G 0 + offset * g 0 + err H * g H - _ - (G H - G 0 + offset * g 0)| ≤ _
  rw [add_sub_assoc, add_sub_cancel_left, mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ (hb.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hk)))
  rw [abs_mul, show max A D * (|g H| / H ^ 2) = max A D / H ^ 2 * |g H| by ring]
  exact mul_le_mul_of_nonneg_right (hH.trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) (abs_nonneg _)

/-! ### Reciprocal weights on the lower half of the logarithmic range -/

open Polynomial

private noncomputable def W (k : ℕ) (z : ℝ) := ((1 - z)⁻¹) ^ k

private lemma W_step (k : ℕ) {z : ℝ} (hz : z < 1) :
    W (k + 1) z = W k z + z * W (k + 1) z := by
  have h : 1 - z ≠ 0 := by linarith
  unfold W
  rw [pow_succ]
  field_simp
  ring

private lemma half_le {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 (T / 2)) : t / T ≤ 1 / 2 :=
  (div_le_iff₀ hT).mpr (by linarith [ht.2])

private lemma cont_W (k : ℕ) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun t => W k (t / T)) (Icc 0 (T / 2)) := by
  unfold W
  apply ContinuousOn.pow
  apply ContinuousOn.inv₀ (by fun_prop)
  exact fun t ht => by linarith [half_le hT ht]

private noncomputable def weightedMoment (k i : ℕ) (T : ℝ) :=
  ∫ t in (0 : ℝ)..T / 2, moment i t * W k (t / T)

private lemma weightedMoment_int (k i : ℕ) {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (fun t => moment i t * W k (t / T)) volume 0 (T / 2) := by
  apply (moment_int i _ _).mul_continuousOn
  rw [uIcc_of_le (by positivity : 0 ≤ T / 2)]
  exact cont_W k hT

private lemma weightedMoment_step (k i : ℕ) {T : ℝ} (hT : 0 < T) :
    weightedMoment (k + 1) i T =
      weightedMoment k i T + weightedMoment (k + 1) (i + 1) T / T := by
  unfold weightedMoment
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add
    (weightedMoment_int k i hT) ((weightedMoment_int (k + 1) (i + 1) hT).div_const T)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by positivity : 0 ≤ T / 2)] at ht
  conv_lhs => dsimp only; rw [W_step k (z := t / T) (by linarith [half_le hT ht])]
  simp only [moment, pow_succ]
  ring

private lemma weightedMoment_bound (k i : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, |weightedMoment k i T| ≤ D := by
  obtain ⟨D, hd, h⟩ := moment_bound i
  have hh : Tendsto (fun T : ℝ => T / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  refine ⟨D * 2 ^ k, by positivity, ?_⟩
  filter_upwards [hh.eventually h, eventually_gt_atTop 0] with T hi ht
  have hp : 0 ≤ T / 2 := by positivity
  refine (intervalIntegral.abs_integral_le_integral_abs hp).trans ?_
  apply le_trans (intervalIntegral.integral_mono_on hp (weightedMoment_int k i ht).abs
    ((moment_int i _ _).abs.mul_const (2 ^ k)) ?_)
  · rw [intervalIntegral.integral_mul_const]
    gcongr
  intro t h
  have hz : 1 / 2 ≤ 1 - t / T := by linarith [half_le ht h]
  rw [abs_mul, W, abs_pow, abs_inv, abs_of_pos (by linarith : 0 < 1 - t / T)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hz) k) (abs_nonneg _)

-- Dividing by T in the recurrence pays for the extra moment in its second term.
private lemma weightedMoment_expansion (n k i : ℕ) :
    ∃ (P : ℝ[X]) (D : ℝ), 0 < D ∧ ∀ᶠ T : ℝ in atTop,
      |weightedMoment k i T - P.eval T⁻¹| ≤ D / T ^ n := by
  induction n generalizing k i with
  | zero =>
    obtain ⟨D, hd, h⟩ := weightedMoment_bound k i
    exact ⟨0, D, hd, by simpa using h⟩
  | succ n ih =>
    induction k with
    | zero =>
      obtain ⟨L, D, hd, h⟩ := moment_limit i (n + 1)
      have hh : Tendsto (fun T : ℝ => T / 2) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      refine ⟨C L, D * 2 ^ (n + 1), by positivity, ?_⟩
      filter_upwards [hh.eventually h] with T ht
      simp only [weightedMoment, W, pow_zero, mul_one, eval_C]
      exact ht.trans_eq (by rw [div_pow, div_div_eq_mul_div])
    | succ k hk =>
      obtain ⟨P, A, ha, hp⟩ := hk
      obtain ⟨Q, B, hb, hq⟩ := ih (k + 1) (i + 1)
      refine ⟨P + X * Q, A + B, by positivity, ?_⟩
      filter_upwards [hp, hq, eventually_gt_atTop 0] with T hP hQ ht
      rw [weightedMoment_step k i ht, eval_add, eval_mul, eval_X]
      rw [show ∀ a b c d : ℝ, a + b / T - (c + T⁻¹ * d) =
        (a - c) + (b - d) / T from fun a b c d => by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos ht, add_div, pow_succ]
      exact add_le_add (by simpa only [pow_succ] using hP)
        ((div_le_div_of_nonneg_right hQ ht.le).trans_eq (by ring))

private lemma deriv_W (k : ℕ) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 (T / 2)) :
    HasDerivAt (fun s => W (k + 1) (s / T)) (((k : ℝ) + 1) / T * W (k + 2) (t / T)) t := by
  have hz : 1 - t / T ≠ 0 := by linarith [half_le hT ht]
  have hd := (((hasDerivAt_id' t).div_const T).const_sub (1 : ℝ)).fun_inv hz
  unfold W
  convert hd.fun_pow (k + 1) using 1
  rw [Nat.add_sub_cancel, pow_succ _ (k + 1), pow_succ _ k]
  push_cast
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private noncomputable def reciprocalWeight (k : ℕ) (T : ℝ) :=
  ∑ p ∈ Nat.primesLE ⌊exp (T / 2)⌋₊, W k (log p / T) / p

private lemma reciprocalWeight_step (k : ℕ) {T : ℝ} (hT : 0 < T) :
    reciprocalWeight (k + 1) T = reciprocalWeight k T +
      (∫ z in (0 : ℝ)..1 / 2, W (k + 1) z) + offset / T +
      err (T / 2) * W (k + 1) (1 / 2) / T -
      ((k : ℝ) + 1) * weightedMoment (k + 2) 0 T / T ^ 2 := by
  let g (t : ℝ) := W (k + 1) (t / T)
  let G (u : ℝ) := ∫ t in (0 : ℝ)..u, g t
  have hG (t : ℝ) (ht : t ∈ Icc 0 (T / 2)) : HasDerivAt G (g t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (deriv_W k hT ht).continuousAt
    · exact ((cont_W (k + 1) hT).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    · have hm : Measurable g := by unfold g W; fun_prop
      exact hm.aestronglyMeasurable.stronglyMeasurableAtFilter
  have h := formula (log_pos (by norm_num)) (by positivity : 0 ≤ T / 2)
    (fun t ht => deriv_W k hT ht) (continuousOn_const.mul (cont_W (k + 2) hT)) hG
  have he : reciprocalWeight (k + 1) T = reciprocalWeight k T +
      (∑ p ∈ Nat.primesLE ⌊exp (T / 2)⌋₊, log p / p * W (k + 1) (log p / T)) / T := by
    rw [reciprocalWeight, reciprocalWeight, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hpr => ?_
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hpr
    have h₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hl := (log_le_iff_le_exp h₀).mpr ((Nat.le_floor_iff (exp_pos _).le).mp hle)
    have hz : log p / T < 1 := (div_lt_one hT).mpr (by linarith)
    conv_lhs => rw [W_step k hz]
    ring
  have hhalf : T / 2 / T = 1 / 2 := by field_simp
  have hG' : G (T / 2) = T * ∫ z in (0 : ℝ)..1 / 2, W (k + 1) z := by
    unfold G g
    rw [intervalIntegral.integral_comp_div _ hT.ne', zero_div, hhalf, smul_eq_mul]
  have hi : (∫ t in (0 : ℝ)..T / 2, err t * (((k : ℝ) + 1) / T * W (k + 2) (t / T))) =
      ((k : ℝ) + 1) / T * weightedMoment (k + 2) 0 T := by
    rw [weightedMoment, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [moment, pow_zero, mul_one]
    ring
  rw [he, h, hi, hG', show G 0 = 0 by simp [G], hhalf, zero_div,
    show W (k + 1) 0 = 1 by simp [W]]
  field_simp
  ring

/-- For each pair of natural numbers `k, n`, the sum over primes `p ≤ exp (T / 2)` of
`(1 - log p / T)⁻ᵏ / p`, minus `log T`, is approximated by a polynomial in `1/T` with
absolute error at most `D / T^n` for some positive `D` and all sufficiently large real `T`. -/
public theorem weighted_reciprocal_expansion (k n : ℕ) :
    ∃ (P : ℝ[X]) (D : ℝ), 0 < D ∧ ∀ᶠ T : ℝ in atTop,
      |(∑ p ∈ Nat.primesLE ⌊exp (T / 2)⌋₊, ((1 - log p / T)⁻¹) ^ k / p) -
        log T - P.eval T⁻¹| ≤ D / T ^ n := by
  change ∃ (P : ℝ[X]) (D : ℝ), 0 < D ∧ ∀ᶠ T : ℝ in atTop,
    |reciprocalWeight k T - log T - P.eval T⁻¹| ≤ D / T ^ n
  have hh : Tendsto (fun T : ℝ => T / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  induction k with
  | zero =>
    obtain ⟨D, hd, h⟩ := recip_bound n
    refine ⟨C (meisselMertensConstant - log 2), D * 2 ^ n, by positivity, ?_⟩
    filter_upwards [hh.eventually h, eventually_gt_atTop 0] with T ht hp
    rw [log_div hp.ne' (by norm_num), div_pow, div_div_eq_mul_div] at ht
    simp only [reciprocalWeight, W, pow_zero, eval_C]
    unfold recip at ht
    convert ht using 2
    ring
  | succ k ih =>
    obtain ⟨P, D, hd, hP⟩ := ih
    obtain ⟨Q, B, hb, hQ⟩ := weightedMoment_expansion n (k + 2) 0
    obtain ⟨A, ha, hA⟩ := err_bound n
    let L := ∫ z in (0 : ℝ)..1 / 2, W (k + 1) z
    let u := W (k + 1) (1 / 2)
    let r : ℝ := k + 1
    have hr : 0 < r := by unfold r; positivity
    refine ⟨P + C L + C offset * X - C r * X ^ 2 * Q,
      D + A * 2 ^ n * |u| + r * B, by positivity, ?_⟩
    filter_upwards [hP, hQ, hh.eventually hA, eventually_ge_atTop 1] with T hp hq he ht
    have ht0 := zero_lt_one.trans_le ht
    rw [div_pow, div_div_eq_mul_div] at he
    have h1 : |err (T / 2) * u / T| ≤ A * 2 ^ n * |u| / T ^ n := by
      rw [abs_div, abs_of_pos ht0, abs_mul]
      exact (div_le_self (by positivity) ht).trans
        ((mul_le_mul_of_nonneg_right he (abs_nonneg u)).trans_eq (by ring))
    have h2 : |r * (weightedMoment (k + 2) 0 T - Q.eval T⁻¹) / T ^ 2| ≤ r * B / T ^ n := by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (pow_pos ht0 2)]
      exact (div_le_self (by positivity) (one_le_pow₀ ht)).trans
        ((mul_le_mul_of_nonneg_left hq hr.le).trans_eq (by ring))
    rw [reciprocalWeight_step k ht0]
    simp only [eval_sub, eval_add, eval_C, eval_mul, eval_X, eval_pow]
    rw [add_div, add_div]
    refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hp h1)) h2))
    congr 1
    unfold L u r
    ring

end MetaMathlibExt.PrimeCounting
