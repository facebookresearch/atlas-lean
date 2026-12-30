/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.CriticalSums
public import MathlibExt.NumberTheory.RobinCriterion.TailIntegral

/-!
# Cosine series over the positive critical ordinates

Pairing conjugate zeros gives a real cosine series. Under RH the mass bound
controls it uniformly on `[1,∞)` and justifies integration for real `s > 1`.
-/

namespace MetaMathlibExt.Robin

private theorem cosine_integral {s : ℝ} (hs : 1 < s) (t : ℝ) :
    HasTailIntegral (fun x => Real.cos (Real.log x * t) / Real.sqrt x) s
      ((s - 1 / 2) / ((s - 1 / 2) ^ 2 + t ^ 2)) := by
  let z := -(s : ℂ) - 1 / 2 + t * Complex.I
  have hz : z.re < -1 := by simp [z]; linarith
  have he : Set.EqOn (fun x : ℝ => Real.cos (Real.log x * t) / Real.sqrt x * x ^ (-s))
      (fun x => ((x : ℂ) ^ z).re) (Set.Ioi 1) := by
    intro x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    dsimp only
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx'.ne'), ← Complex.ofReal_log hx'.le,
      Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    simp only [z, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hx']
    simp only [neg_zero, zero_div, sub_zero, mul_zero, add_zero, zero_add, mul_one]
    rw [mul_sub, Real.exp_sub]
    ring
  have hi := integrableOn_Ioi_cpow_of_lt hz zero_lt_one
  refine ⟨(MeasureTheory.integrableOn_congr_fun he measurableSet_Ioi).mpr hi.re, ?_⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi he]
  refine (integral_re hi).trans ?_
  rw [integral_Ioi_cpow_of_lt hz zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
  change (-1 / (z + 1)).re = _
  rw [show z + 1 = -((s : ℂ) - 1 / 2 - t * Complex.I) by unfold z; ring, neg_div_neg_eq,
    one_div, Complex.inv_re, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, sq]

/-- Paired cosine contribution at a positive critical ordinate, including multiplicity. -/
@[expose] public noncomputable def waveTerm (t : Ordinate) (x : ℝ) : ℝ :=
  2 * xiMass t * (Real.cos (Real.log x * t.val) / Real.sqrt x)

/-- Sum over the positive critical ordinates of paired cosine terms, weighted by
twice the critical mass of each ordinate and divided by `√x`. -/
@[expose] public noncomputable def criticalWave (x : ℝ) : ℝ :=
  ∑' t, waveTerm t x

private theorem wave_bound (t : Ordinate) (x : ℝ) :
    ‖waveTerm t x‖ ≤ 2 * xiMass t / Real.sqrt x := by
  have h : 0 ≤ xiMass t := by unfold xiMass; positivity
  rw [waveTerm, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (show 0 ≤ 2 * xiMass t by positivity), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) (by positivity)

private theorem wave_bound' (t : Ordinate) {x : ℝ} (hx : 1 ≤ x) :
    ‖waveTerm t x‖ ≤ 2 * xiMass t :=
  (wave_bound t x).trans (div_le_self (by unfold xiMass; positivity) (Real.one_le_sqrt.mpr hx))

/-- Under RH the absolute value of the cosine series is at most `1/(20√x)`
for every real `x ≥ 1`. -/
public theorem abs_criticalWave_le (rh : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) :
    |criticalWave x| ≤ 1 / 20 / Real.sqrt x := by
  have hb := ((xiMass_hasSum rh).summable.mul_left 2).div_const (Real.sqrt x)
  rw [← Real.norm_eq_abs, criticalWave]
  refine (norm_tsum_le_tsum_norm (hb.of_norm_bounded fun t => wave_bound t x).norm).trans ?_
  refine (Summable.tsum_le_tsum (fun t => wave_bound t x)
    (hb.of_norm_bounded fun t => wave_bound t x).norm hb).trans ?_
  rw [tsum_div_const, tsum_mul_left]
  exact div_le_div_of_nonneg_right (by linarith [xiMass_lt rh]) (by positivity)

/-- Under RH the paired cosine series is continuous on `[1,∞)`. -/
public theorem continuousOn_criticalWave (rh : RiemannHypothesis) :
    ContinuousOn criticalWave (Set.Ici 1) := by
  refine continuousOn_tsum (s := Set.Ici 1) (f := waveTerm) ?_
    ((xiMass_hasSum rh).summable.mul_left 2)
    (fun t _ hx => wave_bound' t hx)
  intro t x hx
  have hx' : 0 < x := zero_lt_one.trans_le hx
  unfold waveTerm
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))

private theorem wave_integral {s : ℝ} (hs : 1 < s) (t : Ordinate) :
    HasTailIntegral (waveTerm t) s
      (((2 * s - 1) * xiMass t - xiKernel (s - 1 / 2) t) / (s * (s - 1))) := by
  refine ((cosine_integral hs t.val).scale (2 * xiMass t)).congr (fun _ _ => rfl) ?_
  have : 0 < s := by linarith
  have : 0 < s - 1 := by linarith
  have : 0 < s - 1 / 2 := by linarith
  have ht := t.property.1
  unfold xiKernel xiMass
  field_simp
  ring

private theorem countable_ordinates (rh : RiemannHypothesis) : Countable Ordinate := by
  obtain ⟨R, S, hR, hs, _⟩ := exists_disk_sums rh
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun n => (S n).countable_toSet)).mono ?_
  intro t _
  obtain ⟨n, hn⟩ := (hR.eventually (Filter.eventually_gt_atTop t.val)).exists
  exact Set.mem_iUnion.mpr ⟨n, (hs n t).mpr hn⟩

/-- Under RH, for real `s > 1` the integral of the paired cosine series against `x^(-s)` on
`(1,∞)` converges absolutely to `((2s-1) Re(ξ′/ξ)(1) - Re(ξ′/ξ)(s))/(s(s-1))`. -/
public theorem criticalWave_integral (rh : RiemannHypothesis) {s : ℝ} (hs : 1 < s) :
    HasTailIntegral criticalWave s
      (((2 * s - 1) * ((Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 + 1) -
        (logDeriv RiemannXi.riemannXi s).re) / (s * (s - 1))) := by
  let := countable_ordinates rh
  have hk := xiKernel_hasSum rh (show 0 < s - 1 / 2 by linarith)
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    add_sub_cancel] at hk
  refine HasTailIntegral.series (wave_integral hs) ?_
    ((((xiMass_hasSum rh).mul_left (2 * s - 1)).sub hk).div_const _)
  refine (((xiMass_hasSum rh).summable.mul_left 2).div_const (s - 1)).of_nonneg_of_le
    (fun _ => MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro t
  have h := HasTailIntegral.constant hs (2 * xiMass t)
  refine le_trans (MeasureTheory.integral_mono_ae (wave_integral hs t).1.norm h.1 ?_) h.2.le
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hp := Real.rpow_nonneg (zero_le_one.trans hx.le) (-s)
  rw [norm_mul, Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (wave_bound' t hx.le) hp

end MetaMathlibExt.Robin
