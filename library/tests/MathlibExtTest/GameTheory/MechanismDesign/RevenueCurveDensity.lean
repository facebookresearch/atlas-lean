/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RevenueCurveDensity
import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Revenue-curve slopes for a uniform, an equal-revenue and a triangular law

* The uniform law on `[0, b]`, `b > 0`: `v(q) = b (1 - q)`, `P(q) = b q (1 - q)` and
  `P'(q) = b - 2 b q = φ(v(q))` with `φ(p) = 2 p - b`; its hazard `1 / (b - p)` is nondecreasing,
  so the monotone-hazard theorem applies.
* The equal-revenue law with density `x⁻²` on `[1, ∞)`, which has no finite mean:
  `v(q) = 1 / q`, `P(q) = 1` and `P'(q) = 0 = φ(v(q))`; its virtual value is `0`, so `P` is
  concave on `(0, 1)`, while its hazard `1 / p` decreases.
* The uniform law on `[0, 2]` with `I = (0, 1)`: `S(I)` misses `1/5`, whose quantile price `8/5`
  lies outside `I`, so the image hypothesis is on `S(I)`.
* The uniform law on `[-1, 1]`, with a negative lower end: regular, `v(1) = -1`, `P(1) = -1`.
* The right endpoint: `v(1)` is the lower end of the support and `P` is left-continuous at `1`,
  and both laws are regular (`IsRegular`, concavity on `(0, 1]`). The uniform curve has no
  two-sided derivative at `1`, and a function concave on `(0, 1)` with an upward jump at `1` is
  not concave on `(0, 1]`.
* Failed controls. At `q = 0` the equal-revenue curve is not differentiable: `P(0) = 0` by the
  `sSup` convention while `P = 1` on `(0, 1)`. The triangular law `TRI(1, 1/2)` has an atom at
  `1`: its acceptance probability is not differentiable there, and its revenue curve
  `min (q, 1 - q)` has no derivative at the atom's quantile `1/2`.
-/

open Set Filter Topology MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace RevenueCurveDensityTest

/-! ### The uniform law on `[0, b]` -/

/-- The uniform law on `[0, b]`. -/
noncomputable def unif (b : ℝ) : Measure ℝ := ENNReal.ofReal b⁻¹ • volume.restrict (Icc 0 b)

lemma isProbabilityMeasure_unif {b : ℝ} (hb : 0 < b) : IsProbabilityMeasure (unif b) := by
  constructor
  rw [unif, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one]

lemma acceptProb_unif {b : ℝ} (hb : 0 < b) {p : ℝ} (hp : p ∈ Icc 0 b) :
    acceptProb (unif b) p = 1 - ∫ t in (0 : ℝ)..p, (fun _ => b⁻¹) t := by
  have h : Ici p ∩ Icc 0 b = Icc p b := by
    ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hp.1.trans h1, h3⟩
  rw [acceptProb, measureReal_def, unif, smul_apply,
    Measure.restrict_apply measurableSet_Ici, h, Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal
      (mul_nonneg (by positivity) (by linarith [hp.2])), intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  field_simp

lemma integral_unif {b : ℝ} (hb : 0 < b) : ∫ t in (0 : ℝ)..b, (fun _ => b⁻¹) t = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_inv_cancel₀ hb.ne']

/-- **Uniform law: the quantile price and the slope.** For `0 < q < 1`, `v(q) = b (1 - q)` and
`P'(q) = b - 2 b q`, Myerson's virtual value `2 v(q) - b`. -/
theorem uniform_slope {b : ℝ} (hb : 0 < b) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    haveI := isProbabilityMeasure_unif hb
    quantilePrice (unif b) q = b * (1 - q) ∧
      HasDerivAt (revenueCurve (unif b)) (b - 2 * b * q) q := by
  have := isProbabilityMeasure_unif hb
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_revenueCurve_of_density_Icc hb continuousOn_const
    (fun _ _ => inv_pos.2 hb) (integral_unif hb) (fun p hp => acceptProb_unif hb hp) hq
  rw [acceptProb_unif hb (Ioo_subset_Icc_self h1), intervalIntegral.integral_const,
    smul_eq_mul, sub_zero] at h2
  have hv : quantilePrice (unif b) q = b * (1 - q) := by
    field_simp at h2
    linarith
  refine ⟨hv, ?_⟩
  convert h3 using 1
  simp only [SingleParameter.virtualValue, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, hv]
  field_simp
  ring

/-- The uniform revenue curve is `b q (1 - q)` on `(0, 1)`. -/
example {b : ℝ} (hb : 0 < b) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    revenueCurve (unif b) q = b * q * (1 - q) := by
  rw [revenueCurve, (uniform_slope hb hq).1]
  ring

/-- At `b = 2` and `q = 1/4`: `v = 3/2` and `P'(1/4) = 1`. -/
example : quantilePrice (unif 2) (1 / 4) = 3 / 2 ∧
    HasDerivAt (revenueCurve (unif 2)) 1 (1 / 4) := by
  obtain ⟨h1, h2⟩ := uniform_slope (b := 2) (by norm_num) (q := 1 / 4) ⟨by norm_num, by norm_num⟩
  refine ⟨by rw [h1]; norm_num, ?_⟩
  convert h2 using 1
  norm_num

/-- The uniform hazard `(1/b) / (1 - p/b)` is nondecreasing on `(0, b)`, so the uniform law is
regular (`IsRegular`: concave revenue curve on `(0, 1]`) by the monotone-hazard theorem. -/
example {b : ℝ} (hb : 0 < b) :
    haveI := isProbabilityMeasure_unif hb
    IsRegular (unif b) := by
  have := isProbabilityMeasure_unif hb
  refine isRegular_of_monotoneOn_hazard_Icc hb continuousOn_const
    (fun _ _ => inv_pos.2 hb) (integral_unif hb) (fun p hp => acceptProb_unif hb hp) ?_
  intro x hx y hy hxy
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hx' : 0 < 1 - x * b⁻¹ := by
    rw [sub_pos, ← div_eq_mul_inv, div_lt_one hb]; exact hx.2
  have hy' : 0 < 1 - y * b⁻¹ := by
    rw [sub_pos, ← div_eq_mul_inv, div_lt_one hb]; exact hy.2
  have : 1 - y * b⁻¹ ≤ 1 - x * b⁻¹ := by
    have := mul_le_mul_of_nonneg_right hxy (inv_pos.2 hb).le; linarith
  exact div_le_div_of_nonneg_left (inv_pos.2 hb).le hy' this

/-- **The right endpoint.** `v(1) = 0` and `P(1) = 0`, the left limit of `b q (1 - q)`. -/
theorem uniform_one {b : ℝ} (hb : 0 < b) :
    haveI := isProbabilityMeasure_unif hb
    quantilePrice (unif b) 1 = 0 ∧ revenueCurve (unif b) 1 = 0 ∧
      Tendsto (revenueCurve (unif b)) (𝓝[<] 1) (𝓝 0) := by
  have := isProbabilityMeasure_unif hb
  exact revenueCurve_one_of_density_Icc hb continuousOn_const (fun _ _ => inv_pos.2 hb)
    (integral_unif hb) (fun p hp => acceptProb_unif hb hp)

/-- **Continuity at `1` is not a derivative at `1`.** The uniform curve is `b q (1 - q)` on
`(0, 1]`, with left slope `-b` at `1`, and `0` for `q > 1` by the `sSup` convention, so it has no
two-sided derivative at `1`. -/
example {b : ℝ} (hb : 0 < b) :
    haveI := isProbabilityMeasure_unif hb
    ¬ ∃ d, HasDerivAt (revenueCurve (unif b)) d 1 := by
  have := isProbabilityMeasure_unif hb
  rintro ⟨d, hd⟩
  have hgt : ∀ q, 1 < q → revenueCurve (unif b) q = 0 := fun q hq => by
    have he : {v | q ≤ acceptProb (unif b) v} = ∅ := eq_empty_of_forall_notMem fun v hv => by
      have := acceptProb_le_one (μ := unif b) v
      simp only [mem_ofPred_eq] at hv
      linarith
    rw [revenueCurve, quantilePrice, he, Real.sSup_empty, mul_zero]
  obtain ⟨-, h1, -⟩ := uniform_one hb
  have hle : ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve (unif b) q = b * q * (1 - q) := fun q hq => by
    rcases eq_or_lt_of_le hq.2 with h | hlt
    · rw [h, h1]; ring
    · rw [revenueCurve, (uniform_slope hb ⟨hq.1, hlt⟩).1]; ring
  have hr : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) d (Ici 1) 1 := by
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ h1.symm
    filter_upwards [self_mem_nhdsWithin] with q (hq : 1 ≤ q)
    rcases eq_or_lt_of_le hq with h | hlt
    · rw [← h]; exact h1.symm
    · exact (hgt q hlt).symm
  have hl : HasDerivWithinAt (fun q : ℝ => b * q * (1 - q)) d (Iic 1) 1 := by
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hle 1 ⟨one_pos, le_rfl⟩).symm
    filter_upwards [inter_mem_nhdsWithin (Iic (1 : ℝ)) (Ioi_mem_nhds (show (0 : ℝ) < 1 by
      norm_num))] with q ⟨hq1, hq0⟩
    exact (hle q ⟨hq0, hq1⟩).symm
  have hD : HasDerivAt (fun q : ℝ => b * q * (1 - q)) (-b) 1 :=
    (((hasDerivAt_id' (1 : ℝ)).const_mul b).mul ((hasDerivAt_id' (1 : ℝ)).const_sub 1)).congr_deriv
      (by ring)
  have e1 := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ hr (hasDerivWithinAt_const _ _ 0)
  have e2 := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ hl hD.hasDerivWithinAt
  linarith

/-! ### The hypothesis is on the image `S(I)` -/

/-- **`S(I)` must contain `(0, 1)`, not just the image of `S` over all prices.** For the uniform
law on `[0, 2]` and `I = (0, 1)`, the acceptance probability is `S(p) = 1 - p/2` on `[0, 2]`, so
`S(I) = (1/2, 1)` misses `q = 1/5`, and the quantile price of `1/5` is `8/5`, outside `I`. So `hasDerivAt_revenueCurve_of_surjOn_acceptProb` cannot be applied with this `I`,
and its conclusion `v(q) ∈ I` fails at `q = 1/5`. -/
example :
    haveI := isProbabilityMeasure_unif (b := 2) (by norm_num)
    (¬ ∃ p ∈ Ioo (0 : ℝ) 1, acceptProb (unif 2) p = 1 / 5) ∧
      quantilePrice (unif 2) (1 / 5) = 8 / 5 ∧ quantilePrice (unif 2) (1 / 5) ∉ Ioo (0 : ℝ) 1 := by
  have := isProbabilityMeasure_unif (b := 2) (by norm_num)
  have hv : quantilePrice (unif 2) (1 / 5) = 8 / 5 := by
    rw [(uniform_slope (b := 2) (by norm_num) (q := 1 / 5) ⟨by norm_num, by norm_num⟩).1]
    norm_num
  refine ⟨?_, hv, by rw [hv]; norm_num⟩
  rintro ⟨p, hp, hS⟩
  rw [acceptProb_unif (by norm_num) ⟨hp.1.le, by linarith [hp.2]⟩, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero] at hS
  linarith [hp.2]

/-! ### A negative lower end: the uniform law on `[-1, 1]` -/

/-- The uniform law on `[-1, 1]`. -/
noncomputable def unifPM : Measure ℝ := ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1) 1)

instance : IsProbabilityMeasure unifPM := by
  constructor
  rw [unifPM, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma acceptProb_unifPM {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) :
    acceptProb unifPM p = 1 - ∫ t in (-1 : ℝ)..p, (fun _ => (1 / 2 : ℝ)) t := by
  have h : Ici p ∩ Icc (-1) 1 = Icc p 1 := by
    ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hp.1.trans h1, h3⟩
  rw [acceptProb, measureReal_def, unifPM, smul_apply,
    Measure.restrict_apply measurableSet_Ici, h, Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal
      (mul_nonneg (by norm_num) (by linarith [hp.2])), intervalIntegral.integral_const,
    smul_eq_mul]
  ring

lemma integral_unifPM : ∫ t in (-1 : ℝ)..1, (fun _ => (1 / 2 : ℝ)) t = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- **A regular law with a negative lower end.** The uniform law on `[-1, 1]` has virtual value
`2 p - 1`, so it is regular; its quantile price at `1` is `-1` and `P(1) = -1`. -/
example : IsRegular unifPM ∧ quantilePrice unifPM 1 = -1 ∧ revenueCurve unifPM 1 = -1 := by
  have hS := fun p (hp : p ∈ Icc (-1 : ℝ) 1) => acceptProb_unifPM hp
  obtain ⟨h1, h2, -⟩ := revenueCurve_one_of_density_Icc (by norm_num) continuousOn_const
    (fun _ _ => by norm_num) integral_unifPM hS
  refine ⟨(isRegular_iff_of_density_Icc (by norm_num) continuousOn_const (fun _ _ => by norm_num)
    integral_unifPM hS).2 fun x _ y _ hxy => ?_, h1, h2⟩
  simp only [SingleParameter.virtualValue, intervalIntegral.integral_const, smul_eq_mul]
  linarith

/-! ### The equal-revenue law on `[1, ∞)` -/

/-- The equal-revenue law: density `x⁻²` on `(1, ∞)`. -/
noncomputable def eqRev : Measure ℝ :=
  (volume.restrict (Ioi 1)).withDensity fun x => ENNReal.ofReal (x ^ (-2 : ℝ))

lemma eqRev_Ici {p : ℝ} (hp : 1 ≤ p) : eqRev (Ici p) = ENNReal.ofReal p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have h3 : ∫⁻ x in Ici p, ENNReal.ofReal (x ^ (-2 : ℝ)) =
      ∫⁻ x in Ioi p, ENNReal.ofReal (x ^ (-2 : ℝ)) := setLIntegral_congr Ioi_ae_eq_Ici.symm
  have hsub : Ioi p ⊆ Ici p ∩ Ioi 1 := fun x (hx : p < x) => ⟨le_of_lt hx, lt_of_le_of_lt hp hx⟩
  rw [eqRev, withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    le_antisymm ((lintegral_mono_set inter_subset_left).trans h3.le) (lintegral_mono_set hsub)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hp0)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      Real.rpow_nonneg (hp0.trans hx).le _), integral_Ioi_rpow_of_lt (by norm_num) hp0]
  norm_num [Real.rpow_neg_one]

instance : IsProbabilityMeasure eqRev := by
  constructor
  rw [eqRev, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        Real.rpow_nonneg (one_pos.trans hx).le _), integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

lemma acceptProb_eqRev {p : ℝ} (hp : p ∈ Ici (1 : ℝ)) :
    acceptProb eqRev p = 1 - ∫ t in (1 : ℝ)..p, t ^ (-2 : ℝ) := by
  have hp0 : 0 < p := by linarith [mem_Ici.1 hp]
  rw [acceptProb, measureReal_def, eqRev_Ici hp, ENNReal.toReal_ofReal (inv_pos.2 hp0).le,
    integral_rpow (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le hp]; simp only [mem_Icc, not_and, not_le]; intro h; linarith⟩)]
  norm_num [Real.rpow_neg_one]
  ring

lemma continuousOn_eqRev_density : ContinuousOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ici 1) :=
  fun x hx =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [mem_Ici.1 hx]))).continuousWithinAt

/-- **Equal-revenue law: the slope is zero.** For `0 < q < 1`, `v(q) = 1 / q`, the revenue
curve is `1` there, and `P'(q) = 0`, the virtual value `v - (1/v) / v⁻² = 0`. No finite mean
is needed. -/
theorem eqRev_slope {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    quantilePrice eqRev q = q⁻¹ ∧ revenueCurve eqRev q = 1 ∧
      HasDerivAt (revenueCurve eqRev) 0 q := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_revenueCurve_of_density_Ici continuousOn_eqRev_density
    (fun p hp => Real.rpow_pos_of_pos (one_pos.trans hp) _) (fun p hp => acceptProb_eqRev hp) hq
  have hv0 : 0 < quantilePrice eqRev q := one_pos.trans h1
  have hS : acceptProb eqRev (quantilePrice eqRev q) = (quantilePrice eqRev q)⁻¹ := by
    rw [acceptProb, measureReal_def, eqRev_Ici h1.le, ENNReal.toReal_ofReal (inv_pos.2 hv0).le]
  have hv : quantilePrice eqRev q = q⁻¹ := inv_eq_iff_eq_inv.1 (hS ▸ h2)
  refine ⟨hv, by rw [revenueCurve, hv, mul_inv_cancel₀ hq.1.ne'], ?_⟩
  convert h3 using 1
  rw [← acceptProb_eqRev h1.le, hS, Real.rpow_neg hv0.le,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

/-- The equal-revenue law is regular (`IsRegular`): its virtual value is constant. -/
example : IsRegular eqRev := by
  refine (isRegular_iff_of_density_Ici continuousOn_eqRev_density
    (fun p hp => Real.rpow_pos_of_pos (one_pos.trans hp) _) (fun p hp => acceptProb_eqRev hp)).2 ?_
  have h : EqOn (fun p : ℝ => p - (1 - ∫ t in (1 : ℝ)..p, t ^ (-2 : ℝ)) / p ^ (-2 : ℝ))
      (fun _ => 0) (Ioi 1) := fun p hp => by
    have hp0 : 0 < p := one_pos.trans hp
    simp only
    rw [← acceptProb_eqRev (le_of_lt hp), acceptProb, measureReal_def, eqRev_Ici (le_of_lt hp),
      ENNReal.toReal_ofReal (inv_pos.2 hp0).le, Real.rpow_neg hp0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
    ring
  exact h.symm.congr_monotoneOn.1 monotoneOn_const

/-- **The right endpoint.** `v(1) = 1` and `P(1) = 1`, so `P = 1` on all of `(0, 1]`. -/
example : quantilePrice eqRev 1 = 1 ∧ revenueCurve eqRev 1 = 1 := by
  obtain ⟨h1, h2, -⟩ := revenueCurve_one_of_density_Ici continuousOn_eqRev_density
    (fun p hp => Real.rpow_pos_of_pos (one_pos.trans hp) _) (fun p hp => acceptProb_eqRev hp)
  exact ⟨h1, h2⟩

/-- Its hazard `p⁻² / p⁻¹ = 1 / p` is not nondecreasing: the law is regular but not MHR. -/
example : ¬ MonotoneOn (fun t : ℝ => t ^ (-2 : ℝ) / (1 - ∫ u in (1 : ℝ)..t, u ^ (-2 : ℝ)))
    (Ioi 1) := by
  intro h
  have key (t : ℝ) (ht : 1 < t) :
      t ^ (-2 : ℝ) / (1 - ∫ u in (1 : ℝ)..t, u ^ (-2 : ℝ)) = t⁻¹ := by
    have ht0 : 0 < t := one_pos.trans ht
    rw [← acceptProb_eqRev (le_of_lt ht), acceptProb, measureReal_def, eqRev_Ici (le_of_lt ht),
      ENNReal.toReal_ofReal (inv_pos.2 ht0).le, Real.rpow_neg ht0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have := h (show (2 : ℝ) ∈ Ioi 1 by norm_num) (show (3 : ℝ) ∈ Ioi 1 by norm_num) (by norm_num)
  simp only at this
  rw [key 2 (by norm_num), key 3 (by norm_num)] at this
  norm_num at this

/-- **Failed control at `q = 0`.** The equal-revenue curve is `0` at `0` and `1` on `(0, 1)`, so
it has no derivative at `0`: the interior `0 < q` cannot be dropped. -/
example : revenueCurve eqRev 0 = 0 ∧ ¬ ∃ d, HasDerivAt (revenueCurve eqRev) d 0 := by
  refine ⟨by rw [revenueCurve, zero_mul], ?_⟩
  rintro ⟨d, hd⟩
  have hc := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h1 : Tendsto (revenueCurve eqRev) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
    exact (eqRev_slope hq).2.1.symm
  have h0 : revenueCurve eqRev 0 = 0 := by rw [revenueCurve, zero_mul]
  rw [h0] at hc
  exact absurd (tendsto_nhds_unique h1 hc) one_ne_zero

end RevenueCurveDensityTest

/-! ### Failed control at an atom: `TRI(1, 1/2)` -/

namespace RevenueCurveDensityTest

/-- `TRI(1, 1/2)`: top value `1`, scale `1`, atom of mass `1/2` at `1`. -/
noncomputable def θ : TriParam := ⟨1, 1, one_pos, one_pos⟩

/-- At the atom the acceptance probability jumps from `1/2` to `0`, so it has no derivative
there: the density hypothesis of the theorems fails. -/
example : ¬ ∃ d, HasDerivAt (acceptProb (triLaw θ)) d 1 := by
  rintro ⟨d, hd⟩
  have hc := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  have h1 : Tendsto (acceptProb (triLaw θ)) (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 1 < p)
    rw [acceptProb_triLaw, ite_eq_left (show θ.v < p from hp)]
  have h0 : acceptProb (triLaw θ) 1 = 1 / 2 := by
    rw [acceptProb_triLaw]
    simp only [θ]
    norm_num
  rw [h0] at hc
  norm_num at hc
  exact absurd (tendsto_nhds_unique h1 hc) (by norm_num)

/-- **Failed control at the atom's quantile.** The revenue curve `min (q, 1 - q)` has slope `1`
on the left of `1/2` and `-1` on the right, so it has no derivative at `1/2`. -/
example : ¬ ∃ d, HasDerivAt (revenueCurve (triLaw θ)) d (1 / 2) := by
  rintro ⟨d, hd⟩
  have hP (q : ℝ) (hq : q ∈ Ioc (0 : ℝ) 1) : revenueCurve (triLaw θ) q = min q (1 - q) := by
    rw [revenueCurve_triLaw θ hq.1 hq.2]; simp only [θ, one_mul]
  have hl : HasDerivWithinAt (fun q : ℝ => q) d (Iic (1 / 2)) (1 / 2) := by
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (by rw [hP _ ⟨by norm_num, by norm_num⟩]; norm_num)
    filter_upwards [inter_mem_nhdsWithin (Iic (1 / 2 : ℝ))
      (Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))]
      with q ⟨hq1, hq2⟩
    rw [hP q ⟨hq2.1, hq2.2.le⟩, min_eq_left (by linarith [mem_Iic.1 hq1])]
  have hr : HasDerivWithinAt (fun q : ℝ => 1 - q) d (Ici (1 / 2)) (1 / 2) := by
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (by rw [hP _ ⟨by norm_num, by norm_num⟩]; norm_num)
    filter_upwards [inter_mem_nhdsWithin (Ici (1 / 2 : ℝ))
      (Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))]
      with q ⟨hq1, hq2⟩
    rw [hP q ⟨hq2.1, hq2.2.le⟩, min_eq_right (by linarith [mem_Ici.1 hq1])]
  have e1 := (uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _ hl (hasDerivWithinAt_id _ _)
  have e2 := (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _ hr
    ((hasDerivWithinAt_id _ _).const_sub 1)
  rw [e1] at e2
  norm_num at e2

/-! ### Concavity on `(0, 1)` alone does not extend to `(0, 1]` -/

/-- A function that is `0` on `(0, 1)` and `1` at `1`. -/
noncomputable def jump (q : ℝ) : ℝ := if q = 1 then 1 else 0

/-- **Control.** `jump` is concave on `(0, 1)` but not on `(0, 1]`: the value at `1` lies above
the chord, since `(1/2) jump (1/2) + (1/2) jump 1 = 1/2 > 0 = jump (3/4)`. The missing hypothesis
is left-continuity at `1`, which fails. -/
example : ConcaveOn ℝ (Ioo (0 : ℝ) 1) jump ∧ ¬ ConcaveOn ℝ (Ioc (0 : ℝ) 1) jump ∧
    ¬ Tendsto jump (𝓝[<] 1) (𝓝 (jump 1)) := by
  refine ⟨(concaveOn_const (0 : ℝ) (convex_Ioo 0 1)).congr fun q hq => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [jump]; rw [ite_eq_right hq.2.ne]
  · have := h.2 (show (1 / 2 : ℝ) ∈ Ioc 0 1 by norm_num) (show (1 : ℝ) ∈ Ioc 0 1 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    norm_num [jump] at this
  · have h0 : Tendsto jump (𝓝[<] 1) (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with q (hq : q < 1)
      simp only [jump]; rw [ite_eq_right hq.ne])
    have := tendsto_nhds_unique h0 h
    norm_num [jump] at this

end RevenueCurveDensityTest

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.hasDerivAt_revenueCurve_of_density_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_revenueCurve_of_density_Icc

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isRegular_iff_of_density_Ici' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isRegular_iff_of_density_Ici

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isRegular_iff_of_density_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isRegular_iff_of_density_Icc
