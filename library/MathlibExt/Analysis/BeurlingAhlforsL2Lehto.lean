/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlfors
import all MathlibExt.Analysis.BeurlingAhlforsL2
import MathlibExt.Analysis.BeurlingAhlforsMartingaleBound
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lehto's sharp lower bound for the Beurling--Ahlfors transform

This file proves Lehto's sharp lower bound `pstar p - 1 ≤ beurlingNorm p` for all `1 < p`
via smooth radial-angular test functions and the Wirtinger--Beurling identity `B (∂̄ g) = ∂ g`,
reusing the `L²` Fourier-multiplier identification from `MathlibExt.Analysis.BeurlingAhlforsL2`
and the existence of finite admissible `L^p` bounds from
`MathlibExt.Analysis.BeurlingAhlforsMartingaleBound`.
-/

namespace MathlibExt.Analysis.BeurlingAhlforsL2Lehto

open MeasureTheory Filter Topology Set Complex
open MathlibExt.Analysis.BeurlingAhlfors
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace

/-! ### Polar coordinate helpers and `L²`/`L^p` interfaces -/

private lemma measurableSet_gt_norm (ε : ℝ) :
    MeasurableSet {w : ℂ | ε < ‖w‖} :=
  measurableSet_lt measurable_const continuous_norm.measurable

private lemma measurableSet_lt_norm (R : ℝ) :
    MeasurableSet {w : ℂ | ‖w‖ < R} :=
  measurableSet_lt continuous_norm.measurable measurable_const

private lemma measurableSet_annulus (a b : ℝ) :
    MeasurableSet {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} :=
  (measurableSet_gt_norm a).inter (measurableSet_lt_norm b)

private theorem polarCoord_symm_eq_mul_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  push_cast
  ring

private theorem lintegral_radial {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w : ℂ, f ‖w‖ = ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * f r := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have hcongr : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)),
      ENNReal.ofReal p.1 • f ‖Complex.polarCoord.symm p‖ = ENNReal.ofReal p.1 * f p.1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    simp only [smul_eq_mul, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
  rw [lintegral_congr_ae hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hf1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f p.1) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp measurable_fst)
  rw [lintegral_prod _ hf1.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  congr 2
  ring

private theorem lintegral_norm_rpow_Ioi {s ε : ℝ} (hs : s < -2) (hε : 0 < ε) :
    ∫⁻ w in {w : ℂ | ε < ‖w‖}, ENNReal.ofReal (‖w‖ ^ s) =
      ENNReal.ofReal (-2 * Real.pi * ε ^ (s + 2) / (s + 2)) := by
  have hmeas : Measurable (fun r : ℝ =>
      Set.indicator (Ioi ε) (fun t => ENNReal.ofReal (t ^ s)) r) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).indicator measurableSet_Ioi
  rw [← lintegral_indicator (measurableSet_gt_norm ε)]
  have h1 : Set.indicator {w : ℂ | ε < ‖w‖} (fun w : ℂ => ENNReal.ofReal (‖w‖ ^ s)) =
      fun w : ℂ => Set.indicator (Ioi ε) (fun r => ENNReal.ofReal (r ^ s)) ‖w‖ := by
    ext w; by_cases hw : ε < ‖w‖ <;> simp [hw]
  rw [h1, lintegral_radial hmeas]
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      Set.indicator (Ioi ε) (fun t => ENNReal.ofReal (t ^ s)) r =
      ∫⁻ r in Ioi ε, ENNReal.ofReal (r ^ (s + 1)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext r
    by_cases hr : ε < r
    · have hr0 : 0 < r := hε.trans hr
      have hrm : r ∈ Ioi ε := hr
      have hr0m : r ∈ Ioi (0 : ℝ) := hr0
      rw [indicator_of_mem hr0m, indicator_of_mem hrm, indicator_of_mem hrm,
        ← ENNReal.ofReal_mul hr0.le]
      congr 1
      rw [Real.rpow_add hr0, Real.rpow_one, mul_comm]
    · by_cases hr0 : 0 < r <;> simp [hr, hr0]
  rw [h2]
  have hint : IntegrableOn (fun r : ℝ => r ^ (s + 1)) (Ioi ε) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hε
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_Ioi_rpow_of_lt (by linarith) hε, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsp : s + 1 + 1 = s + 2 := by ring
    rw [hsp]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (hε.trans hr).le _

private theorem integrableOn_norm_rpow_Ioi {s ε : ℝ} (hs : s < -2) (hε : 0 < ε) :
    IntegrableOn (fun w : ℂ => ‖w‖ ^ s) {w : ℂ | ε < ‖w‖} := by
  have hm : AEStronglyMeasurable (fun w : ℂ => ‖w‖ ^ s)
      (volume.restrict {w : ℂ | ε < ‖w‖}) :=
    (continuous_norm.measurable.pow_const s).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ w in {w : ℂ | ε < ‖w‖}, ‖‖w‖ ^ s‖ₑ =
      ∫⁻ w in {w : ℂ | ε < ‖w‖}, ENNReal.ofReal (‖w‖ ^ s) := by
    refine setLIntegral_congr_fun (measurableSet_gt_norm ε) fun w _ => ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg w) s)]
  rw [hcongr, lintegral_norm_rpow_Ioi hs hε]
  exact ENNReal.ofReal_lt_top

private lemma volume_closedBall_complex (z : ℂ) (r : ℝ) :
    volume (Metric.closedBall z r) = ENNReal.ofReal r ^ 2 * NNReal.pi := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, Complex.volume_ball]

private lemma eNorm_eq_ofReal_norm (z : ℂ) : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by
  rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg z)]

private theorem beurlingTransform_ae_eq_transform {f : ℂ → ℂ} (hf : MemLp f 2 volume) :
    beurlingTransform f =ᵐ[volume] (BeurlingAhlforsWanted.transform (hf.toLp f) : ℂ → ℂ) := by
  let g := BeurlingAhlforsWanted.transform (hf.toLp f)
  have hlim := IsUnifLocDoublingMeasure.ae_tendsto_average volume
    ((Lp.memLp g).locallyIntegrable (by norm_num)) 1
  filter_upwards [hlim] with z hz
  apply Tendsto.limUnder_eq
  refine (hz (fun _ : ℝ ↦ z) id tendsto_id ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact Metric.mem_closedBall_self (by simpa using (le_of_lt hr))
  · filter_upwards [self_mem_nhdsWithin] with r hr using
      (BeurlingAhlforsWanted.trunc_eq_average f hf z r hr).symm

/- For every `p > 1`, the Beurling--Ahlfors transform has a finite admissible `L^p` bound,
obtained directly from `BeurlingAhlforsMartingaleBound.isBound_four_mul_pstar_sub_one`. -/
public theorem exists_isBound {p : ℝ} (hp : 1 < p) : ∃ C : ℝ, 0 ≤ C ∧ IsBound p C :=
  ⟨4 * (pstar p - 1), by linarith [two_le_pstar hp],
    BeurlingAhlforsMartingaleBound.isBound_four_mul_pstar_sub_one hp⟩

/-! ### Section 5: Wirtinger--Beurling identity, Lehto's sharp lower bound, and `L²` norm -/

private noncomputable def wirtingerZ (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ g w 1 - Complex.I * fderiv ℝ g w Complex.I)

private noncomputable def wirtingerZBar (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ g w 1 + Complex.I * fderiv ℝ g w Complex.I)

private noncomputable def evalCLM (v : ℂ) : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L => L v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖v‖ (fun L => (L.le_opNorm v).trans_eq (mul_comm _ _))

private theorem beurlingTransform_wirtinger {g : ℂ → ℂ} (hg : Integrable g volume)
    (hdiff : Differentiable ℝ g) (hg' : Integrable (fderiv ℝ g) volume)
    (hdz2 : MemLp (wirtingerZ g) 2 volume) (hdzb2 : MemLp (wirtingerZBar g) 2 volume) :
    beurlingTransform (wirtingerZBar g) =ᵐ[volume] wirtingerZ g := by
  have hdv : ∀ v : ℂ, Integrable (fun w => fderiv ℝ g w v) volume := fun v =>
    (evalCLM v).integrable_comp hg'
  have hF_v : ∀ (v ξ : ℂ),
      𝓕 (fun w => fderiv ℝ g w v) ξ =
        (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ)) * 𝓕 g ξ := by
    intro v ξ
    have hcomm : 𝓕 (fun w => fderiv ℝ g w v) ξ = (𝓕 (fderiv ℝ g) ξ) v := by
      rw [Real.fourier_eq, Real.fourier_eq]
      have hint_char : Integrable (fun w => Real.fourierChar (-inner ℝ w ξ) • fderiv ℝ g w)
          volume := by
        refine hg'.norm.mono' ?_ ?_
        · exact ((Real.continuous_fourierChar.comp
            (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
            hg'.aestronglyMeasurable
        · exact Eventually.of_forall fun w => by
            rw [Circle.norm_smul]
      have hc := (evalCLM v).integral_comp_comm hint_char
      refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans hc
      change Real.fourierChar (-inner ℝ w ξ) • (evalCLM v (fderiv ℝ g w)) =
        evalCLM v (Real.fourierChar (-inner ℝ w ξ) • fderiv ℝ g w)
      exact ((evalCLM v).map_smul (Real.fourierChar (-inner ℝ w ξ) : ℂ) (fderiv ℝ g w)).symm
    rw [hcomm, Real.fourier_fderiv hg hdiff hg']
    simp only [VectorFourier.fourierSMulRight_apply, neg_apply, innerSL_apply_apply ℝ,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
    ring
  have hinner1 : ∀ ξ : ℂ, inner ℝ ξ (1 : ℂ) = ξ.re := fun ξ => by
    rw [Complex.inner]; simp
  have hinnerI : ∀ ξ : ℂ, inner ℝ ξ Complex.I = ξ.im := fun ξ => by
    rw [Complex.inner]; simp
  have hdz1 : Integrable (wirtingerZ g) volume :=
    ((hdv 1).sub ((hdv Complex.I).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hdzb1 : Integrable (wirtingerZBar g) volume :=
    ((hdv 1).add ((hdv Complex.I).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hF_lin : ∀ {a b : ℂ → ℂ} (ha : Integrable a volume) (hb : Integrable b volume)
      (c₁ c₂ : ℂ) (ξ : ℂ),
      𝓕 (fun w => c₁ * a w + c₂ * b w) ξ = c₁ * 𝓕 a ξ + c₂ * 𝓕 b ξ := by
    intro a b ha hb c₁ c₂ ξ
    have hca : Integrable (fun w => Real.fourierChar (-inner ℝ w ξ) • (c₁ * a w)) volume := by
      refine (ha.const_mul c₁).norm.mono' ?_
        (Eventually.of_forall fun w => by rw [Circle.norm_smul])
      exact ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
        (ha.const_mul c₁).aestronglyMeasurable
    have hcb : Integrable (fun w => Real.fourierChar (-inner ℝ w ξ) • (c₂ * b w)) volume := by
      refine (hb.const_mul c₂).norm.mono' ?_
        (Eventually.of_forall fun w => by rw [Circle.norm_smul])
      exact ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
        (hb.const_mul c₂).aestronglyMeasurable
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    have hrew : (fun w => Real.fourierChar (-inner ℝ w ξ) • (c₁ * a w + c₂ * b w)) =
        fun w => Real.fourierChar (-inner ℝ w ξ) • (c₁ * a w) +
          Real.fourierChar (-inner ℝ w ξ) • (c₂ * b w) := by ext w; rw [smul_add]
    rw [hrew, integral_add hca hcb]
    have hs : ∀ (c : ℂ) (f : ℂ → ℂ),
        ∫ w, Real.fourierChar (-inner ℝ w ξ) • (c * f w) =
          c * ∫ w, Real.fourierChar (-inner ℝ w ξ) • f w := fun c f => by
      rw [← integral_const_mul]
      congr 1; ext w
      simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [hs c₁ a, hs c₂ b]
  have hF_dz : ∀ ξ : ℂ,
      𝓕 (wirtingerZ g) ξ = (Real.pi * Complex.I * starRingEnd ℂ ξ) * 𝓕 g ξ := by
    intro ξ
    have heq : wirtingerZ g =
        fun w => (1 / 2 : ℂ) * fderiv ℝ g w 1 + (-(1 / 2 : ℂ) * Complex.I) *
          fderiv ℝ g w Complex.I := by ext w; simp [wirtingerZ]; ring
    rw [heq, hF_lin (hdv 1) (hdv Complex.I), hF_v 1 ξ, hF_v Complex.I ξ, hinner1, hinnerI]
    have hconj : starRingEnd ℂ ξ = (ξ.re : ℂ) - Complex.I * (ξ.im : ℂ) := by
      apply Complex.ext <;> simp
    rw [hconj]; ring
  have hF_dzb : ∀ ξ : ℂ,
      𝓕 (wirtingerZBar g) ξ = (Real.pi * Complex.I * ξ) * 𝓕 g ξ := by
    intro ξ
    have heq : wirtingerZBar g =
        fun w => (1 / 2 : ℂ) * fderiv ℝ g w 1 + ((1 / 2 : ℂ) * Complex.I) *
          fderiv ℝ g w Complex.I := by ext w; simp [wirtingerZBar]; ring
    rw [heq, hF_lin (hdv 1) (hdv Complex.I), hF_v 1 ξ, hF_v Complex.I ξ, hinner1, hinnerI]
    have hxi : Real.pi * Complex.I * ξ =
        Real.pi * Complex.I * ((ξ.re : ℂ) + Complex.I * (ξ.im : ℂ)) := by
      congr 1; apply Complex.ext <;> simp
    rw [hxi]; ring
  have hFL2 : 𝓕 (BeurlingAhlforsWanted.transform (hdzb2.toLp (wirtingerZBar g))) =
      𝓕 (hdz2.toLp (wirtingerZ g)) := by
    apply Lp.ext
    have hft : 𝓕 (BeurlingAhlforsWanted.transform (hdzb2.toLp (wirtingerZBar g))) =
        (BeurlingAhlforsWanted.memLp_symbol_mul
          (𝓕 (hdzb2.toLp (wirtingerZBar g)))).toLp _ := by
      simp only [BeurlingAhlforsWanted.transform, FourierTransform.fourier_fourierInv_eq]
    rw [hft]
    have hne0 : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [(BeurlingAhlforsWanted.memLp_symbol_mul _).coeFn_toLp,
      BeurlingAhlforsWanted.fourier_coe_ae hdzb2 hdzb1,
      BeurlingAhlforsWanted.fourier_coe_ae hdz2 hdz1, hne0] with ξ h1 h2 h3 hξ
    rw [h1, h2, h3, hF_dzb, hF_dz]
    simp only [BeurlingAhlforsWanted.symbol]
    field_simp
  have hL2_eq : BeurlingAhlforsWanted.transform (hdzb2.toLp (wirtingerZBar g)) =
      hdz2.toLp (wirtingerZ g) :=
    (Lp.fourierTransformₗᵢ ℂ ℂ).injective hFL2
  filter_upwards [beurlingTransform_ae_eq_transform hdzb2, hdz2.coeFn_toLp] with z hz1 hz2
  rw [hz1, hL2_eq, hz2]

private lemma integrable_norm_rpow_mul_exp_neg_sq {s : ℝ} (hs : 0 ≤ s) {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : ℂ => ‖w‖ ^ s * Real.exp (-c * ‖w‖ ^ 2)) volume := by
  set k : ℕ := Nat.ceil (s / 2) + 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge : s / 2 + 2 ≤ (k : ℝ) := by
    have := Nat.le_ceil (s / 2)
    push_cast [k]; linarith
  have hexp_bound : ∀ r : ℝ, 0 < r →
      Real.exp (-c * r ^ 2) ≤ ((k : ℝ) / c) ^ k * r ^ (-(2 * (k : ℝ))) := by
    intro r hr
    have h1 : c * r ^ 2 / (k : ℝ) ≤ Real.exp (c * r ^ 2 / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (c * r ^ 2 / (k : ℝ))]
    have hpow : (c * r ^ 2 / (k : ℝ)) ^ k ≤ Real.exp (c * r ^ 2) := by
      calc (c * r ^ 2 / (k : ℝ)) ^ k
          ≤ (Real.exp (c * r ^ 2 / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (c * r ^ 2 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (c * r ^ 2) := by congr 1; field_simp
    have hpos_l : 0 < (c * r ^ 2 / (k : ℝ)) ^ k := by positivity
    rw [show -c * r ^ 2 = -(c * r ^ 2) by ring, Real.exp_neg]
    refine (inv_anti₀ hpos_l hpow).trans (le_of_eq ?_)
    rw [Real.rpow_neg hr.le, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, div_pow, mul_pow, div_pow]
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
  have hmeas : AEStronglyMeasurable (fun w : ℂ => ‖w‖ ^ s * Real.exp (-c * ‖w‖ ^ 2)) volume :=
    ((continuous_norm.rpow_const fun _ => Or.inr hs).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  have hball : IntegrableOn (fun w : ℂ => ‖w‖ ^ s * Real.exp (-c * ‖w‖ ^ 2))
      (Metric.closedBall (0 : ℂ) 1) volume := by
    have hvol : volume (Metric.closedBall (0 : ℂ) 1) ≠ ∞ := by
      rw [volume_closedBall_complex]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hvol)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)]
    have h1 : ‖w‖ ^ s ≤ 1 := Real.rpow_le_one (norm_nonneg _) hw hs
    have h2 : Real.exp (-c * ‖w‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖w‖])
    nlinarith [Real.rpow_nonneg (norm_nonneg w) s, Real.exp_pos (-c * ‖w‖ ^ 2)]
  have hout : IntegrableOn (fun w : ℂ => ‖w‖ ^ s * Real.exp (-c * ‖w‖ ^ 2))
      (Metric.closedBall (0 : ℂ) 1)ᶜ volume := by
    have hcompl : (Metric.closedBall (0 : ℂ) 1)ᶜ = {w : ℂ | (1 : ℝ) < ‖w‖} := by
      ext w; simp [Metric.mem_closedBall, dist_zero_right]
    rw [hcompl]
    refine ((integrableOn_norm_rpow_Ioi (s := -3) (by norm_num) one_pos).const_mul
      (((k : ℝ) / c) ^ k)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_gt_norm 1)] with w hw
    have hw1 : (1 : ℝ) < ‖w‖ := hw
    have hw0 : 0 < ‖w‖ := zero_lt_one.trans hw1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)]
    calc ‖w‖ ^ s * Real.exp (-c * ‖w‖ ^ 2)
        ≤ ‖w‖ ^ s * (((k : ℝ) / c) ^ k * ‖w‖ ^ (-(2 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hexp_bound ‖w‖ hw0) (Real.rpow_nonneg hw0.le _)
      _ = ((k : ℝ) / c) ^ k * ‖w‖ ^ (s - 2 * (k : ℝ)) := by
          rw [mul_left_comm, ← Real.rpow_add hw0, sub_eq_add_neg]
      _ ≤ ((k : ℝ) / c) ^ k * ‖w‖ ^ (-3 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hw1.le (by linarith)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : ℂ) 1)]
  exact hball.union hout

private noncomputable def lehtoPhi (p δ : ℝ) (w : ℂ) : ℝ :=
  (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p) * Real.exp (-‖w‖ ^ 2)

private noncomputable def lehtoPsiDeriv (p δ : ℝ) (w : ℂ) : ℝ :=
  (-(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1) * lehtoPhi p δ w

private noncomputable def lehtoTest (p δ : ℝ) (w : ℂ) : ℂ :=
  starRingEnd ℂ w * (lehtoPhi p δ w : ℂ)

private noncomputable def lehtoTestConj (p δ : ℝ) (w : ℂ) : ℂ :=
  w * (lehtoPhi p δ w : ℂ)

private lemma hasFDerivAt_sq_norm (w : ℂ) :
    HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
  have heq : (fun z : ℂ => ‖z‖ ^ 2) = fun z => z.re ^ 2 + z.im ^ 2 := by
    ext z; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [heq]
  have h1 : HasFDerivAt (fun z : ℂ => z.re ^ 2) ((2 * w.re) • Complex.reCLM) w := by
    have h := (Complex.reCLM.hasFDerivAt (x := w)).mul (Complex.reCLM.hasFDerivAt (x := w))
    have hfun : (fun z : ℂ => z.re ^ 2) = fun z => Complex.reCLM z * Complex.reCLM z := by
      ext z; simp [sq]
    rw [hfun]
    refine h.congr_fderiv ?_
    ext v; simp; ring
  have h2 : HasFDerivAt (fun z : ℂ => z.im ^ 2) ((2 * w.im) • Complex.imCLM) w := by
    have h := (Complex.imCLM.hasFDerivAt (x := w)).mul (Complex.imCLM.hasFDerivAt (x := w))
    have hfun : (fun z : ℂ => z.im ^ 2) = fun z => Complex.imCLM z * Complex.imCLM z := by
      ext z; simp [sq]
    rw [hfun]
    refine h.congr_fderiv ?_
    ext v; simp; ring
  exact h1.add h2

private lemma hasFDerivAt_lehtoPhi {p δ : ℝ} (_hp : 1 < p) (hδ : 0 < δ) (w : ℂ) :
    HasFDerivAt (lehtoPhi p δ)
      (lehtoPsiDeriv p δ w • ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM)) w := by
  have hpos : 0 < ‖w‖ ^ 2 + δ ^ 2 := by positivity
  have hpsi : HasDerivAt (fun t : ℝ => (t + δ ^ 2) ^ (-1 / p) * Real.exp (-t))
      (lehtoPsiDeriv p δ w) (‖w‖ ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ => (t + δ ^ 2) ^ (-1 / p))
        ((-1 / p) * (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p - 1)) (‖w‖ ^ 2) :=
      (((hasDerivAt_id (‖w‖ ^ 2)).add_const (δ ^ 2)).rpow_const (p := -1 / p)
        (Or.inl hpos.ne')).congr_deriv (by simp only [id]; ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-‖w‖ ^ 2)) (‖w‖ ^ 2) :=
      ((hasDerivAt_id (‖w‖ ^ 2)).neg.exp).congr_deriv (by simp only [Pi.neg_apply, id]; ring)
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    have hexp : (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p - 1) =
        (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
    rw [lehtoPsiDeriv, lehtoPhi, hexp]; ring
  exact hpsi.comp_hasFDerivAt w (hasFDerivAt_sq_norm w)

private lemma lehtoTest_wirtinger {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    Differentiable ℝ (lehtoTest p δ) ∧
    (∀ w, wirtingerZ (lehtoTest p δ) w =
      (starRingEnd ℂ w) ^ 2 * (lehtoPsiDeriv p δ w : ℂ)) ∧
    (∀ w, wirtingerZBar (lehtoTest p δ) w =
      (lehtoPhi p δ w : ℂ) + ((‖w‖ ^ 2 : ℝ) : ℂ) * (lehtoPsiDeriv p δ w : ℂ)) ∧
    (∀ w, ‖fderiv ℝ (lehtoTest p δ) w‖ ≤
      |lehtoPhi p δ w| + 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w|) := by
  have hfd : ∀ w : ℂ, HasFDerivAt (lehtoTest p δ)
      ((lehtoPhi p δ w : ℂ) • Complex.conjCLE.toContinuousLinearMap +
        starRingEnd ℂ w • (Complex.ofRealCLM.comp
          (lehtoPsiDeriv p δ w •
            ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM)))) w := by
    intro w
    have h1 : HasFDerivAt (fun z : ℂ => starRingEnd ℂ z)
        Complex.conjCLE.toContinuousLinearMap w := Complex.conjCLE.hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ => (lehtoPhi p δ z : ℂ))
        (Complex.ofRealCLM.comp (lehtoPsiDeriv p δ w •
          ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM))) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w (hasFDerivAt_lehtoPhi hp hδ w)
    have hm := h1.mul h2
    refine hm.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  refine ⟨fun w => (hfd w).differentiableAt, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · rw [wirtingerZ, (hfd w).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, map_one, Complex.conj_I,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
    have hconj : starRingEnd ℂ w = (w.re : ℂ) - Complex.I * (w.im : ℂ) := by
      apply Complex.ext <;> simp
    push_cast; rw [hconj]; ring_nf; rw [Complex.I_sq]; ring
  · rw [wirtingerZBar, (hfd w).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, map_one, Complex.conj_I,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
    have hconj : starRingEnd ℂ w * ((w.re : ℂ) + Complex.I * (w.im : ℂ)) =
        ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      have hw : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by apply Complex.ext <;> simp
      rw [hw, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [← hconj]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [(hfd w).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    have hinner : 2 * w.re * v.re + 2 * w.im * v.im = 2 * inner ℝ w v := by
      rw [Complex.inner]; simp; ring
    have hcs : |2 * w.re * v.re + 2 * w.im * v.im| ≤ 2 * ‖w‖ * ‖v‖ := by
      rw [hinner, abs_mul, abs_of_pos two_pos]
      have h := abs_real_inner_le_norm w v
      linarith
    calc ‖(lehtoPhi p δ w : ℂ) * starRingEnd ℂ v +
          starRingEnd ℂ w * ((lehtoPsiDeriv p δ w * (2 * w.re * v.re + 2 * w.im * v.im) : ℝ) : ℂ)‖
        ≤ ‖(lehtoPhi p δ w : ℂ) * starRingEnd ℂ v‖ +
            ‖starRingEnd ℂ w *
              ((lehtoPsiDeriv p δ w * (2 * w.re * v.re + 2 * w.im * v.im) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |lehtoPhi p δ w| * ‖v‖ +
            ‖w‖ * (|lehtoPsiDeriv p δ w| * |2 * w.re * v.re + 2 * w.im * v.im|) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, RCLike.norm_conj,
            RCLike.norm_conj, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      _ ≤ |lehtoPhi p δ w| * ‖v‖ + ‖w‖ * (|lehtoPsiDeriv p δ w| * (2 * ‖w‖ * ‖v‖)) := by
          gcongr
      _ = (|lehtoPhi p δ w| + 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w|) * ‖v‖ := by ring

private lemma lehtoTestConj_wirtinger {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    Differentiable ℝ (lehtoTestConj p δ) ∧
    (∀ w, wirtingerZ (lehtoTestConj p δ) w =
      (lehtoPhi p δ w : ℂ) + ((‖w‖ ^ 2 : ℝ) : ℂ) * (lehtoPsiDeriv p δ w : ℂ)) ∧
    (∀ w, wirtingerZBar (lehtoTestConj p δ) w =
      w ^ 2 * (lehtoPsiDeriv p δ w : ℂ)) ∧
    (∀ w, ‖fderiv ℝ (lehtoTestConj p δ) w‖ ≤
      |lehtoPhi p δ w| + 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w|) := by
  have hfd : ∀ w : ℂ, HasFDerivAt (lehtoTestConj p δ)
      ((lehtoPhi p δ w : ℂ) • ContinuousLinearMap.id ℝ ℂ +
        w • (Complex.ofRealCLM.comp
          (lehtoPsiDeriv p δ w •
            ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM)))) w := by
    intro w
    have h1 : HasFDerivAt (fun z : ℂ => z) (ContinuousLinearMap.id ℝ ℂ) w := hasFDerivAt_id w
    have h2 : HasFDerivAt (fun z : ℂ => (lehtoPhi p δ z : ℂ))
        (Complex.ofRealCLM.comp (lehtoPsiDeriv p δ w •
          ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM))) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w (hasFDerivAt_lehtoPhi hp hδ w)
    have hm := h1.mul h2
    refine hm.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  refine ⟨fun w => (hfd w).differentiableAt, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · rw [wirtingerZ, (hfd w).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      smul_eq_mul]
    have hconj : w * ((w.re : ℂ) - Complex.I * (w.im : ℂ)) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      have hwc : (w.re : ℂ) - Complex.I * (w.im : ℂ) = starRingEnd ℂ w := by
        apply Complex.ext <;> simp
      rw [hwc, Complex.mul_conj', Complex.ofReal_pow]
    rw [← hconj]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [wirtingerZBar, (hfd w).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      smul_eq_mul]
    have hw : w ^ 2 = w * ((w.re : ℂ) + Complex.I * (w.im : ℂ)) := by
      have h : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by apply Complex.ext <;> simp
      rw [h, sq]
    rw [hw]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [(hfd w).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul]
    have hinner : 2 * w.re * v.re + 2 * w.im * v.im = 2 * inner ℝ w v := by
      rw [Complex.inner]; simp; ring
    have hcs : |2 * w.re * v.re + 2 * w.im * v.im| ≤ 2 * ‖w‖ * ‖v‖ := by
      rw [hinner, abs_mul, abs_of_pos two_pos]
      linarith [abs_real_inner_le_norm w v]
    calc ‖(lehtoPhi p δ w : ℂ) * v +
          w * ((lehtoPsiDeriv p δ w * (2 * w.re * v.re + 2 * w.im * v.im) : ℝ) : ℂ)‖
        ≤ ‖(lehtoPhi p δ w : ℂ) * v‖ +
            ‖w * ((lehtoPsiDeriv p δ w * (2 * w.re * v.re + 2 * w.im * v.im) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |lehtoPhi p δ w| * ‖v‖ +
            ‖w‖ * (|lehtoPsiDeriv p δ w| * |2 * w.re * v.re + 2 * w.im * v.im|) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      _ ≤ |lehtoPhi p δ w| * ‖v‖ + ‖w‖ * (|lehtoPsiDeriv p δ w| * (2 * ‖w‖ * ‖v‖)) := by gcongr
      _ = (|lehtoPhi p δ w| + 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w|) * ‖v‖ := by ring

private lemma lehto_regularity {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    Integrable (lehtoTest p δ) volume ∧ Integrable (fderiv ℝ (lehtoTest p δ)) volume ∧
    MemLp (wirtingerZ (lehtoTest p δ)) 2 volume ∧
    MemLp (wirtingerZBar (lehtoTest p δ)) 2 volume ∧
    Integrable (lehtoTestConj p δ) volume ∧ Integrable (fderiv ℝ (lehtoTestConj p δ)) volume ∧
    MemLp (wirtingerZ (lehtoTestConj p δ)) 2 volume ∧
    MemLp (wirtingerZBar (lehtoTestConj p δ)) 2 volume := by
  have hp0 : 0 < p := by linarith
  have hphi_le : ∀ w : ℂ, |lehtoPhi p δ w| ≤ (δ ^ 2) ^ (-1 / p) * Real.exp (-‖w‖ ^ 2) := by
    intro w
    have hnn : 0 ≤ lehtoPhi p δ w :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    rw [abs_of_nonneg hnn, lehtoPhi]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg ‖w‖]) (by
      rw [neg_div]; linarith [div_pos one_pos hp0])
  have hpsi_le : ∀ w : ℂ, |lehtoPsiDeriv p δ w| ≤
      (1 / p * (δ ^ 2)⁻¹ + 1) * (δ ^ 2) ^ (-1 / p) * Real.exp (-‖w‖ ^ 2) := by
    intro w
    rw [lehtoPsiDeriv, abs_mul]
    have h1 : |-(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1| ≤ 1 / p * (δ ^ 2)⁻¹ + 1 := by
      have hneg : -(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1 ≤ 0 := by
        have : 0 ≤ 1 / p * (‖w‖ ^ 2 + δ ^ 2)⁻¹ := by positivity
        linarith
      rw [abs_of_nonpos hneg]
      have hinv : (‖w‖ ^ 2 + δ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith [sq_nonneg ‖w‖])
      nlinarith [div_pos one_pos hp0]
    calc |-(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1| * |lehtoPhi p δ w|
        ≤ (1 / p * (δ ^ 2)⁻¹ + 1) * ((δ ^ 2) ^ (-1 / p) * Real.exp (-‖w‖ ^ 2)) :=
          mul_le_mul h1 (hphi_le w) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  set C₀ : ℝ := (δ ^ 2) ^ (-1 / p)
  set C₁ : ℝ := (1 / p * (δ ^ 2)⁻¹ + 1) * C₀
  have hI0 : Integrable (fun w : ℂ => Real.exp (-‖w‖ ^ 2)) volume := by
    simpa using integrable_norm_rpow_mul_exp_neg_sq (s := 0) le_rfl one_pos
  have hI1 : Integrable (fun w : ℂ => ‖w‖ * Real.exp (-‖w‖ ^ 2)) volume := by
    simpa using integrable_norm_rpow_mul_exp_neg_sq (s := 1) zero_le_one one_pos
  have hI2 : Integrable (fun w : ℂ => ‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) volume := by
    simpa [Real.rpow_two] using integrable_norm_rpow_mul_exp_neg_sq (s := 2) (by norm_num) one_pos
  have hI0_2 : Integrable (fun w : ℂ => Real.exp (-2 * ‖w‖ ^ 2)) volume := by
    simpa using integrable_norm_rpow_mul_exp_neg_sq (s := 0) le_rfl two_pos
  have hI4_2 : Integrable (fun w : ℂ => ‖w‖ ^ 4 * Real.exp (-2 * ‖w‖ ^ 2)) volume := by
    refine (integrable_norm_rpow_mul_exp_neg_sq (s := (4 : ℝ)) (by norm_num) two_pos).congr
      (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcont_phi : Continuous (lehtoPhi p δ) :=
    ((continuous_norm.pow 2 |>.add continuous_const).rpow_const fun w =>
      Or.inl (show ‖w‖ ^ 2 + δ ^ 2 ≠ 0 by positivity)).mul
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg)
  have hcont_psi : Continuous (lehtoPsiDeriv p δ) :=
    ((continuous_const.mul ((continuous_norm.pow 2 |>.add continuous_const).inv₀ fun w =>
      show ‖w‖ ^ 2 + δ ^ 2 ≠ 0 by positivity)).sub continuous_const).mul hcont_phi
  obtain ⟨hd1, hz1, hzb1, hfd1⟩ := lehtoTest_wirtinger hp hδ
  obtain ⟨hd2, hz2, hzb2, hfd2⟩ := lehtoTestConj_wirtinger hp hδ
  have hdom_fd : Integrable (fun w : ℂ =>
      C₀ * Real.exp (-‖w‖ ^ 2) + 2 * C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))) volume :=
    (hI0.const_mul C₀).add (hI2.const_mul (2 * C₁))
  have hfd_bound : ∀ w, |lehtoPhi p δ w| + 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤
      C₀ * Real.exp (-‖w‖ ^ 2) + 2 * C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := fun w =>
    add_le_add (hphi_le w) (by
      calc 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w|
          ≤ 2 * ‖w‖ ^ 2 * (C₁ * Real.exp (-‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpsi_le w) (by positivity)
        _ = 2 * C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by ring)
  have hmem2_from_bound : ∀ {u : ℂ → ℂ}, Continuous u →
      (∀ w, ‖u w‖ ≤ C₀ * Real.exp (-‖w‖ ^ 2) + C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))) →
      MemLp u 2 volume := by
    intro u hu hub
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hu.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hsq_int : Integrable (fun w : ℂ =>
        2 * C₀ ^ 2 * Real.exp (-2 * ‖w‖ ^ 2) +
          2 * C₁ ^ 2 * (‖w‖ ^ 4 * Real.exp (-2 * ‖w‖ ^ 2))) volume :=
      (hI0_2.const_mul (2 * C₀ ^ 2)).add (hI4_2.const_mul (2 * C₁ ^ 2))
    have hle : ∀ w, ‖u w‖ ^ 2 ≤
        2 * C₀ ^ 2 * Real.exp (-2 * ‖w‖ ^ 2) +
          2 * C₁ ^ 2 * (‖w‖ ^ 4 * Real.exp (-2 * ‖w‖ ^ 2)) := by
      intro w
      have h1 := hub w
      have hsq : ‖u w‖ ^ 2 ≤
          2 * (C₀ * Real.exp (-‖w‖ ^ 2)) ^ 2 +
            2 * (C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))) ^ 2 := by
        nlinarith [sq_nonneg (C₀ * Real.exp (-‖w‖ ^ 2) - C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))),
          norm_nonneg (u w)]
      have hexp2 : (Real.exp (-‖w‖ ^ 2)) ^ 2 = Real.exp (-2 * ‖w‖ ^ 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc ‖u w‖ ^ 2 ≤ 2 * (C₀ * Real.exp (-‖w‖ ^ 2)) ^ 2 +
            2 * (C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))) ^ 2 := hsq
        _ = 2 * C₀ ^ 2 * (Real.exp (-‖w‖ ^ 2)) ^ 2 +
            2 * C₁ ^ 2 * (‖w‖ ^ 4 * (Real.exp (-‖w‖ ^ 2)) ^ 2) := by ring
        _ = 2 * C₀ ^ 2 * Real.exp (-2 * ‖w‖ ^ 2) +
            2 * C₁ ^ 2 * (‖w‖ ^ 4 * Real.exp (-2 * ‖w‖ ^ 2)) := by rw [hexp2]
    have hfin : ∫⁻ w : ℂ, ‖u w‖ₑ ^ 2 ≤ ∫⁻ w : ℂ, ENNReal.ofReal
        (2 * C₀ ^ 2 * Real.exp (-2 * ‖w‖ ^ 2) +
          2 * C₁ ^ 2 * (‖w‖ ^ 4 * Real.exp (-2 * ‖w‖ ^ 2))) := by
      refine lintegral_mono fun w => ?_
      rw [eNorm_eq_ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
      exact ENNReal.ofReal_le_ofReal (hle w)
    refine ne_top_of_le_ne_top ?_ hfin
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int
      (Eventually.of_forall fun w => by positivity)]
    exact ENNReal.ofReal_ne_top
  have hcont_test : Continuous (lehtoTest p δ) :=
    Complex.continuous_conj.mul (Complex.continuous_ofReal.comp hcont_phi)
  have hcont_testC : Continuous (lehtoTestConj p δ) :=
    continuous_id.mul (Complex.continuous_ofReal.comp hcont_phi)
  have hcont_dz1 : Continuous (wirtingerZ (lehtoTest p δ)) := by
    have heq : wirtingerZ (lehtoTest p δ) =
        fun w => (starRingEnd ℂ w) ^ 2 * (lehtoPsiDeriv p δ w : ℂ) := funext hz1
    rw [heq]; exact (Complex.continuous_conj.pow 2).mul (Complex.continuous_ofReal.comp hcont_psi)
  have hcont_dzb1 : Continuous (wirtingerZBar (lehtoTest p δ)) := by
    have heq : wirtingerZBar (lehtoTest p δ) =
        fun w => (lehtoPhi p δ w : ℂ) + ((‖w‖ ^ 2 : ℝ) : ℂ) * (lehtoPsiDeriv p δ w : ℂ) :=
      funext hzb1
    rw [heq]
    exact (Complex.continuous_ofReal.comp hcont_phi).add
      ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).mul
        (Complex.continuous_ofReal.comp hcont_psi))
  have hcont_dz2 : Continuous (wirtingerZ (lehtoTestConj p δ)) := by
    have heq : wirtingerZ (lehtoTestConj p δ) = wirtingerZBar (lehtoTest p δ) := by
      ext w; rw [hz2, hzb1]
    rw [heq]; exact hcont_dzb1
  have hcont_dzb2 : Continuous (wirtingerZBar (lehtoTestConj p δ)) := by
    have heq : wirtingerZBar (lehtoTestConj p δ) =
        fun w => w ^ 2 * (lehtoPsiDeriv p δ w : ℂ) := funext hzb2
    rw [heq]; exact (continuous_id.pow 2).mul (Complex.continuous_ofReal.comp hcont_psi)
  have hfd_meas1 : AEStronglyMeasurable (fderiv ℝ (lehtoTest p δ)) volume :=
    (measurable_fderiv ℝ (lehtoTest p δ)).aestronglyMeasurable
  have hfd_meas2 : AEStronglyMeasurable (fderiv ℝ (lehtoTestConj p δ)) volume :=
    (measurable_fderiv ℝ (lehtoTestConj p δ)).aestronglyMeasurable
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hI1.const_mul C₀).mono' hcont_test.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [lehtoTest, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ * |lehtoPhi p δ w| ≤ ‖w‖ * (C₀ * Real.exp (-‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hphi_le w) (norm_nonneg _)
      _ = C₀ * (‖w‖ * Real.exp (-‖w‖ ^ 2)) := by ring
  · exact hdom_fd.mono' hfd_meas1 (Eventually.of_forall fun w => (hfd1 w).trans (hfd_bound w))
  · refine hmem2_from_bound hcont_dz1 fun w => ?_
    rw [hz1, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by
      calc ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ ‖w‖ ^ 2 * (C₁ * Real.exp (-‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpsi_le w) (sq_nonneg _)
        _ = C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by ring
    linarith [mul_nonneg (Real.rpow_nonneg (sq_nonneg δ) (-1 / p)) (Real.exp_pos (-‖w‖ ^ 2)).le]
  · refine hmem2_from_bound hcont_dzb1 fun w => ?_
    rw [hzb1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hphi_le w
    · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_eq_abs]
      calc ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ ‖w‖ ^ 2 * (C₁ * Real.exp (-‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpsi_le w) (sq_nonneg _)
        _ = C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by ring
  · refine (hI1.const_mul C₀).mono' hcont_testC.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [lehtoTestConj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ * |lehtoPhi p δ w| ≤ ‖w‖ * (C₀ * Real.exp (-‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hphi_le w) (norm_nonneg _)
      _ = C₀ * (‖w‖ * Real.exp (-‖w‖ ^ 2)) := by ring
  · exact hdom_fd.mono' hfd_meas2 (Eventually.of_forall fun w => (hfd2 w).trans (hfd_bound w))
  · refine hmem2_from_bound hcont_dz2 fun w => ?_
    rw [hz2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hphi_le w
    · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_eq_abs]
      calc ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ ‖w‖ ^ 2 * (C₁ * Real.exp (-‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpsi_le w) (sq_nonneg _)
        _ = C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by ring
  · refine hmem2_from_bound hcont_dzb2 fun w => ?_
    rw [hzb2, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by
      calc ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ ‖w‖ ^ 2 * (C₁ * Real.exp (-‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpsi_le w) (sq_nonneg _)
        _ = C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by ring
    linarith [mul_nonneg (Real.rpow_nonneg (sq_nonneg δ) (-1 / p)) (Real.exp_pos (-‖w‖ ^ 2)).le]

private lemma lehto_E1_bound {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    ∫⁻ w : ℂ, ‖δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w‖ₑ ^ p ≤
      ENNReal.ofReal (Real.pi / p) := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ w : ℂ, ‖δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w‖ₑ ^ p ≤
      ENNReal.ofReal (δ ^ (2 * p) * (‖w‖ ^ 2 + δ ^ 2) ^ (-p - 1)) := by
    intro w
    have hpos : 0 < ‖w‖ ^ 2 + δ ^ 2 := by positivity
    have hnn : 0 ≤ δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w := by
      unfold lehtoPhi; positivity
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [lehtoPhi, ← mul_assoc, Real.mul_rpow (by positivity) (Real.exp_pos _).le]
    have hexp_le : (Real.exp (-‖w‖ ^ 2)) ^ p ≤ 1 :=
      Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖w‖]))
        hp0.le
    calc (δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p)) ^ p *
          (Real.exp (-‖w‖ ^ 2)) ^ p
        ≤ (δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p)) ^ p * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ ^ (2 * p) * (‖w‖ ^ 2 + δ ^ 2) ^ (-p - 1) := by
          rw [mul_one, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_neg_one (‖w‖ ^ 2 + δ ^ 2), ← Real.rpow_mul hpos.le,
            ← Real.rpow_mul hpos.le, mul_assoc, ← Real.rpow_add hpos]
          congr 1
          · rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
            congr 1
          · congr 1; have hp_ne : p ≠ 0 := hp0.ne'; field_simp; ring
  have hrad_int : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r * ENNReal.ofReal (δ ^ (2 * p) * (r ^ 2 + δ ^ 2) ^ (-p - 1)) =
      ENNReal.ofReal (1 / (2 * p)) := by
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal r * ENNReal.ofReal (δ ^ (2 * p) * (r ^ 2 + δ ^ 2) ^ (-p - 1)) =
          ENNReal.ofReal (δ ^ (2 * p) * (r * (r ^ 2 + δ ^ 2) ^ (-p - 1))) := fun r hr => by
      rw [← ENNReal.ofReal_mul (le_of_lt hr)]; congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    have hint : IntegrableOn (fun r : ℝ => r * (r ^ 2 + δ ^ 2) ^ (-p - 1)) (Ioi 0) volume := by
      have hmeas : AEStronglyMeasurable (fun r : ℝ => r * (r ^ 2 + δ ^ 2) ^ (-p - 1))
          (volume.restrict (Ioi 0)) :=
        (continuous_id.mul (((continuous_pow 2).add continuous_const).rpow_const fun r =>
          Or.inl (show r ^ 2 + δ ^ 2 ≠ 0 by positivity))).aestronglyMeasurable
      have h1 : IntegrableOn (fun r : ℝ => r * (r ^ 2 + δ ^ 2) ^ (-p - 1)) (Ioc 0 1) volume :=
        (continuous_id.mul (((continuous_pow 2).add continuous_const).rpow_const fun r =>
          Or.inl (show r ^ 2 + δ ^ 2 ≠ 0 by positivity))).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have h2 : IntegrableOn (fun r : ℝ => r * (r ^ 2 + δ ^ 2) ^ (-p - 1)) (Ioi 1) volume := by
        refine (integrableOn_Ioi_rpow_of_lt (a := -2 * p - 1) (by linarith) one_pos).mono'
          (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr1 : (1 : ℝ) < r := hr
        have hr0 : 0 < r := zero_lt_one.trans hr1
        rw [Real.norm_of_nonneg (mul_nonneg hr0.le (Real.rpow_nonneg (by positivity) _))]
        have h1 : (r ^ 2 + δ ^ 2) ^ (-p - 1) ≤ (r ^ 2) ^ (-p - 1) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hr0 2) (by linarith [sq_nonneg δ]) (by linarith)
        calc r * (r ^ 2 + δ ^ 2) ^ (-p - 1) ≤ r * (r ^ 2) ^ (-p - 1) :=
              mul_le_mul_of_nonneg_left h1 hr0.le
          _ = r ^ (-2 * p - 1) := by
              rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
              conv_lhs => arg 1; rw [← Real.rpow_one r]
              rw [← Real.rpow_add hr0]
              congr 1; push_cast; ring
      exact (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)) ▸ h1.union h2
    have hF : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -((t ^ 2 + δ ^ 2) ^ (-p)) / (2 * p))
        (r * (r ^ 2 + δ ^ 2) ^ (-p - 1)) r := by
      intro r _
      have hpos : 0 < r ^ 2 + δ ^ 2 := by positivity
      have ha : HasDerivAt (fun t : ℝ => t ^ 2 + δ ^ 2) (2 * r) r := by
        simpa [pow_one] using (hasDerivAt_pow 2 r).add_const (δ ^ 2)
      have hb := (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hpos.ne')).comp r ha
      have hc := (hb.neg).div_const (2 * p)
      refine hc.congr_deriv ?_
      have hp_ne : p ≠ 0 := hp0.ne'
      field_simp
    have hF_lim : Tendsto (fun t : ℝ => -((t ^ 2 + δ ^ 2) ^ (-p)) / (2 * p)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun t : ℝ => t ^ 2 + δ ^ 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
      have ht2 : Tendsto (fun t : ℝ => (t ^ 2 + δ ^ 2) ^ (-p)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hp0).comp ht1
      simpa using (ht2.neg).div_const (2 * p)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hF hint hF_lim
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (δ ^ (2 * p))) ?_]
    · rw [integral_const_mul, hval]
      congr 1
      rw [zero_pow two_ne_zero, zero_add, zero_sub, neg_div, neg_neg,
        ← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le, mul_div_assoc',
        ← Real.rpow_add hδ]
      have hexp : 2 * p + ((2 : ℕ) : ℝ) * -p = 0 := by push_cast; ring
      rw [hexp, Real.rpow_zero]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (by positivity)
        (mul_nonneg (le_of_lt hr) (Real.rpow_nonneg (by positivity) _))
  have hmeas_rad : Measurable (fun r : ℝ =>
      ENNReal.ofReal (δ ^ (2 * p) * (r ^ 2 + δ ^ 2) ^ (-p - 1))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (((measurable_id.pow_const 2).add measurable_const).pow_const _))
  calc ∫⁻ w : ℂ, ‖δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w‖ₑ ^ p
      ≤ ∫⁻ w : ℂ, ENNReal.ofReal (δ ^ (2 * p) * (‖w‖ ^ 2 + δ ^ 2) ^ (-p - 1)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
            ENNReal.ofReal (δ ^ (2 * p) * (r ^ 2 + δ ^ 2) ^ (-p - 1)) :=
        lintegral_radial hmeas_rad
    _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 / (2 * p)) := by rw [hrad_int]
    _ = ENNReal.ofReal (Real.pi / p) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

/- Sharp lower bound `p* - 1 ≤ C` for any admissible `L^p` bound constant `C` (`p > 1`). -/
public theorem pstar_sub_one_le_of_isBound {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (hB : IsBound p C) : pstar p - 1 ≤ C := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hΦ_cont : ∀ δ : ℝ, 0 < δ → Continuous (lehtoPhi p δ) := fun δ hδ =>
    ((continuous_norm.pow 2 |>.add continuous_const).rpow_const fun w =>
      Or.inl (show ‖w‖ ^ 2 + δ ^ 2 ≠ 0 by positivity)).mul
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg)
  have hI_E2 : Integrable (fun w : ℂ => ‖w‖ ^ (2 * p - 2) * Real.exp (-p * ‖w‖ ^ 2)) volume :=
    integrable_norm_rpow_mul_exp_neg_sq (by linarith) hp0
  set C₂ : ℝ := (∫ w : ℂ, ‖w‖ ^ (2 * p - 2) * Real.exp (-p * ‖w‖ ^ 2)) ^ (1 / p)
  have hC₂_nonneg : 0 ≤ C₂ := Real.rpow_nonneg
    (integral_nonneg fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le) _
  set C₁ : ℝ := (Real.pi / p) ^ (1 / p)
  have hC₁_nonneg : 0 ≤ C₁ := Real.rpow_nonneg (by positivity) _
  have hE1_eLp : ∀ δ : ℝ, 0 < δ →
      eLpNorm (fun w : ℂ => δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C₁ := by
    intro δ hδ
    have hmeas : AEStronglyMeasurable
        (fun w : ℂ => δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w) volume :=
      ((continuous_const.mul ((continuous_norm.pow 2 |>.add continuous_const).inv₀ fun w =>
        show ‖w‖ ^ 2 + δ ^ 2 ≠ 0 by positivity)).mul (hΦ_cont δ hδ)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp0.le]
    calc (∫⁻ w : ℂ, ‖δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w‖ₑ ^ p) ^ (1 / p)
        ≤ ENNReal.ofReal (Real.pi / p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (lehto_E1_bound hp hδ) (by positivity)
      _ = ENNReal.ofReal C₁ := ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
  have hE2_eLp : ∀ δ : ℝ, 0 < δ →
      eLpNorm (fun w : ℂ => ‖w‖ ^ 2 * lehtoPhi p δ w) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C₂ := by
    intro δ hδ
    have hmeas : AEStronglyMeasurable (fun w : ℂ => ‖w‖ ^ 2 * lehtoPhi p δ w) volume :=
      ((continuous_norm.pow 2).mul (hΦ_cont δ hδ)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp0.le]
    have hpt : ∀ w : ℂ, ‖‖w‖ ^ 2 * lehtoPhi p δ w‖ₑ ^ p ≤
        ENNReal.ofReal (‖w‖ ^ (2 * p - 2) * Real.exp (-p * ‖w‖ ^ 2)) := by
      intro w
      have hnn : 0 ≤ ‖w‖ ^ 2 * lehtoPhi p δ w := by unfold lehtoPhi; positivity
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hw0 : ‖w‖ = 0
      · simp [lehtoPhi, hw0, Real.zero_rpow (by linarith : 2 * p - 2 ≠ 0),
          Real.zero_rpow hp0.ne']
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
        rw [lehtoPhi, ← mul_assoc, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.exp_mul]
        have hexp_eq : -‖w‖ ^ 2 * p = -p * ‖w‖ ^ 2 := by ring
        rw [hexp_eq]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p) ≤ (‖w‖ ^ 2) ^ (-1 / p) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hw_pos 2) (by linarith [sq_nonneg δ])
            (by rw [neg_div]; linarith [div_pos one_pos hp0])
        calc (‖w‖ ^ 2) ^ p * ((‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p)) ^ p
            ≤ (‖w‖ ^ 2) ^ p * ((‖w‖ ^ 2) ^ (-1 / p)) ^ p :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) h1 hp0.le) (by positivity)
          _ = ‖w‖ ^ (2 * p - 2) := by
              rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hw_pos.le, ← Real.rpow_mul hw_pos.le,
                ← Real.rpow_mul hw_pos.le, ← Real.rpow_add hw_pos]
              congr 1; push_cast; have hp_ne : p ≠ 0 := hp0.ne'; field_simp; ring
    have hint_le : ∫⁻ w : ℂ, ‖‖w‖ ^ 2 * lehtoPhi p δ w‖ₑ ^ p ≤
        ENNReal.ofReal (∫ w : ℂ, ‖w‖ ^ (2 * p - 2) * Real.exp (-p * ‖w‖ ^ 2)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI_E2
        (Eventually.of_forall fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.exp_pos _).le)]
      exact lintegral_mono hpt
    calc (∫⁻ w : ℂ, ‖‖w‖ ^ 2 * lehtoPhi p δ w‖ₑ ^ p) ^ (1 / p)
        ≤ ENNReal.ofReal (∫ w : ℂ, ‖w‖ ^ (2 * p - 2) * Real.exp (-p * ‖w‖ ^ 2)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hint_le (by positivity)
      _ = ENNReal.ofReal C₂ := ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.exp_pos _).le) (by positivity)
  have hM_fin : ∀ δ : ℝ, 0 < δ → eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume ≠ ∞ := by
    intro δ hδ
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top (hΦ_cont δ hδ).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    have hI0 : Integrable (fun w : ℂ => Real.exp (-p * ‖w‖ ^ 2)) volume := by
      simpa using integrable_norm_rpow_mul_exp_neg_sq (s := 0) le_rfl hp0
    have hle : ∫⁻ w : ℂ, ‖lehtoPhi p δ w‖ₑ ^ p ≤
        ENNReal.ofReal (δ ^ (-2 : ℝ)) *
          ENNReal.ofReal (∫ w : ℂ, Real.exp (-p * ‖w‖ ^ 2)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI0
        (Eventually.of_forall fun w => (Real.exp_pos _).le),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun w => ?_
      have hnn : 0 ≤ lehtoPhi p δ w := by unfold lehtoPhi; positivity
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [lehtoPhi, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        show -‖w‖ ^ 2 * p = -p * ‖w‖ ^ 2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [← Real.rpow_mul (by positivity), show -1 / p * p = -1 by field_simp, Real.rpow_neg_one,
        Real.rpow_neg hδ.le, Real.rpow_two]
      exact inv_anti₀ (pow_pos hδ 2) (by linarith [sq_nonneg ‖w‖])
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle
  have hM_blowup : ∀ K : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ENNReal.ofReal K ≤ eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume := by
    intro K
    set δ : ℝ := min (1 / 2) (Real.exp (-(max K 1 ^ p / (Real.pi * Real.exp (-p)))))
    have hδ : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨δ, hδ, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top (hΦ_cont δ hδ).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hlog_ge : max K 1 ^ p ≤ Real.pi * Real.exp (-p) * Real.log (1 / δ) := by
      have hle_exp : δ ≤ Real.exp (-(max K 1 ^ p / (Real.pi * Real.exp (-p)))) := min_le_right _ _
      have hlog := Real.log_le_log hδ hle_exp
      rw [Real.log_exp] at hlog
      rw [one_div, Real.log_inv]
      have hpos_den : 0 < Real.pi * Real.exp (-p) := by positivity
      have h1 : max K 1 ^ p / (Real.pi * Real.exp (-p)) ≤ -Real.log δ := by linarith
      rwa [div_le_iff₀ hpos_den, mul_comm] at h1
    have hann_le : ENNReal.ofReal (Real.pi * Real.exp (-p) * Real.log (1 / δ)) ≤
        ∫⁻ w : ℂ, ‖lehtoPhi p δ w‖ₑ ^ p := by
      have hsub : ∫⁻ w in {w : ℂ | δ < ‖w‖ ∧ ‖w‖ < 1},
            ENNReal.ofReal (Real.exp (-p) / 2 * ‖w‖ ^ (-2 : ℝ)) ≤
          ∫⁻ w : ℂ, ‖lehtoPhi p δ w‖ₑ ^ p := by
        refine (setLIntegral_mono' (measurableSet_annulus δ 1) fun w hw => ?_).trans
          (setLIntegral_le_lintegral _ _)
        have hw0 : 0 < ‖w‖ := hδ.trans hw.1
        have hnn : 0 ≤ lehtoPhi p δ w := by unfold lehtoPhi; positivity
        rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [lehtoPhi, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          ← Real.rpow_mul (by positivity), show -1 / p * p = -1 by field_simp, Real.rpow_neg_one,
          ← Real.exp_mul, show -‖w‖ ^ 2 * p = -p * ‖w‖ ^ 2 by ring,
          Real.rpow_neg hw0.le, Real.rpow_two]
        have h1 : (2 * ‖w‖ ^ 2)⁻¹ ≤ (‖w‖ ^ 2 + δ ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith [hw.1])
        have h2 : Real.exp (-p) ≤ Real.exp (-p * ‖w‖ ^ 2) :=
          Real.exp_le_exp.2 (by have hsq : ‖w‖ ^ 2 < 1 := by nlinarith [hw.2, hw0]
                                nlinarith [hsq, hp0])
        calc Real.exp (-p) / 2 * (‖w‖ ^ 2)⁻¹ = (2 * ‖w‖ ^ 2)⁻¹ * Real.exp (-p) := by ring
          _ ≤ (‖w‖ ^ 2 + δ ^ 2)⁻¹ * Real.exp (-p * ‖w‖ ^ 2) :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      have hrad_ann : ∫⁻ w in {w : ℂ | δ < ‖w‖ ∧ ‖w‖ < 1},
            ENNReal.ofReal (Real.exp (-p) / 2 * ‖w‖ ^ (-2 : ℝ)) =
          ENNReal.ofReal (Real.pi * Real.exp (-p) * Real.log (1 / δ)) := by
        rw [← lintegral_indicator (measurableSet_annulus δ 1)]
        have hrew : (fun w : ℂ => {w : ℂ | δ < ‖w‖ ∧ ‖w‖ < 1}.indicator
            (fun w => ENNReal.ofReal (Real.exp (-p) / 2 * ‖w‖ ^ (-2 : ℝ))) w) =
            fun w => (Ioo δ 1).indicator
              (fun r => ENNReal.ofReal (Real.exp (-p) / 2 * r ^ (-2 : ℝ))) ‖w‖ := by
          ext w; by_cases h : δ < ‖w‖ ∧ ‖w‖ < 1 <;> simp [h, mem_Ioo]
        have hm : Measurable fun r : ℝ => (Ioo δ 1).indicator
            (fun r => ENNReal.ofReal (Real.exp (-p) / 2 * r ^ (-2 : ℝ))) r :=
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul (measurable_id.pow_const _))).indicator measurableSet_Ioo
        rw [hrew, lintegral_radial hm]
        have hIoo : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
            (Ioo δ 1).indicator (fun r => ENNReal.ofReal (Real.exp (-p) / 2 * r ^ (-2 : ℝ))) r =
            ENNReal.ofReal (Real.exp (-p) / 2 * Real.log (1 / δ)) := by
          have hset : ∀ r ∈ Ioi (0 : ℝ),
              ENNReal.ofReal r * (Ioo δ 1).indicator
                (fun r => ENNReal.ofReal (Real.exp (-p) / 2 * r ^ (-2 : ℝ))) r =
              (Ioo δ 1).indicator (fun r => ENNReal.ofReal (Real.exp (-p) / 2 * r⁻¹)) r := by
            intro r hr
            by_cases h : r ∈ Ioo δ 1
            · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul (le_of_lt hr)]
              congr 1
              rw [Real.rpow_neg hr.le, Real.rpow_two]
              have hr0 : r ≠ 0 := hr.ne'; field_simp
            · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
          rw [setLIntegral_congr_fun measurableSet_Ioi hset, lintegral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_left.2 (show Ioo δ 1 ⊆ Ioi 0 from fun r hr => hδ.trans hr.1)]
          have hint : IntegrableOn (fun r : ℝ => Real.exp (-p) / 2 * r⁻¹) (Ioo δ 1) volume := by
            have hc : ContinuousOn (fun r : ℝ => Real.exp (-p) / 2 * r⁻¹) (Icc δ 1) :=
              continuousOn_const.mul (continuousOn_inv₀.mono fun r hr => (hδ.trans_le hr.1).ne')
            exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hint]
          · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ1.le,
              intervalIntegral.integral_const_mul,
              integral_inv_of_pos hδ one_pos]
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            exact mul_nonneg (by positivity) (inv_nonneg.2 (hδ.trans hr.1).le)
        rw [hIoo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rwa [hrad_ann] at hsub
    have hK_le : ENNReal.ofReal K ≤ ENNReal.ofReal (max K 1) :=
      ENNReal.ofReal_le_ofReal (le_max_left K 1)
    calc ENNReal.ofReal K ≤ ENNReal.ofReal (max K 1) := hK_le
      _ = ENNReal.ofReal (max K 1 ^ p) ^ (1 / p) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (∫⁻ w : ℂ, ‖lehtoPhi p δ w‖ₑ ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal hlog_ge).trans hann_le) (by positivity)
  have hInequalities : ∀ δ : ℝ, 0 < δ →
      let M := (eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume).toReal
      (1 / p) * M - (1 / p) * C₁ ≤ C * ((1 - 1 / p) * M + (1 / p) * C₁ + C₂) ∧
      (1 - 1 / p) * M - C₂ ≤ C * ((1 / p) * M + C₂) := by
    intro δ hδ
    have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
    obtain ⟨ht1, hfd1, hdz1_2, hdzb1_2, ht2, hfd2, hdz2_2, hdzb2_2⟩ := lehto_regularity hp hδ
    obtain ⟨hd1, hzw1, hzbw1, -⟩ := lehtoTest_wirtinger hp hδ
    obtain ⟨hd2, hzw2, hzbw2, -⟩ := lehtoTestConj_wirtinger hp hδ
    have hB1 : beurlingTransform (wirtingerZBar (lehtoTest p δ)) =ᵐ[volume]
        wirtingerZ (lehtoTest p δ) :=
      beurlingTransform_wirtinger ht1 hd1 hfd1 hdz1_2 hdzb1_2
    have hB2 : beurlingTransform (wirtingerZBar (lehtoTestConj p δ)) =ᵐ[volume]
        wirtingerZ (lehtoTestConj p δ) :=
      beurlingTransform_wirtinger ht2 hd2 hfd2 hdz2_2 hdzb2_2
    have hbound1 := hB (wirtingerZBar (lehtoTest p δ)) hdzb1_2.aestronglyMeasurable
    rw [eLpNorm_congr_ae hB1] at hbound1
    have hbound2 := hB (wirtingerZBar (lehtoTestConj p δ)) hdzb2_2.aestronglyMeasurable
    rw [eLpNorm_congr_ae hB2] at hbound2
    set Φ := lehtoPhi p δ
    set E₁ := fun w : ℂ => δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * Φ w
    set E₂ := fun w : ℂ => ‖w‖ ^ 2 * Φ w
    have hE1_cont : Continuous E₁ :=
      (continuous_const.mul ((continuous_norm.pow 2 |>.add continuous_const).inv₀ fun w =>
        show ‖w‖ ^ 2 + δ ^ 2 ≠ 0 by positivity)).mul (hΦ_cont δ hδ)
    have hE2_cont : Continuous E₂ := (continuous_norm.pow 2).mul (hΦ_cont δ hδ)
    have hnorm_dz1 : ∀ w, ‖wirtingerZ (lehtoTest p δ) w‖ =
        (1 / p) * Φ w - (1 / p) * E₁ w + E₂ w := by
      intro w
      rw [hzw1, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        lehtoPsiDeriv]
      have hphi_nn : 0 ≤ Φ w := by unfold Φ lehtoPhi; positivity
      have hneg : -(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1 ≤ 0 := by
        have : 0 ≤ 1 / p * (‖w‖ ^ 2 + δ ^ 2)⁻¹ := by positivity
        linarith
      rw [abs_mul, abs_of_nonpos hneg, abs_of_nonneg hphi_nn]
      have hfrac : ‖w‖ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ = 1 - δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ := by
        have hpos : ‖w‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
        field_simp; ring
      calc ‖w‖ ^ 2 * (-(-(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1) * Φ w)
          = (1 / p) * (‖w‖ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹) * Φ w + ‖w‖ ^ 2 * Φ w := by ring
        _ = (1 / p) * (1 - δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹) * Φ w + ‖w‖ ^ 2 * Φ w := by rw [hfrac]
        _ = (1 / p) * Φ w - (1 / p) * E₁ w + E₂ w := by simp only [E₁, E₂]; ring
    have hnorm_dzb1 : ∀ w, ‖wirtingerZBar (lehtoTest p δ) w‖ =
        |(1 - 1 / p) * Φ w + (1 / p) * E₁ w - E₂ w| := by
      intro w
      rw [hzbw1, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        lehtoPsiDeriv]
      have hfrac : ‖w‖ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ = 1 - δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ := by
        have hpos : ‖w‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
        field_simp; ring
      congr 1
      calc Φ w + ‖w‖ ^ 2 * ((-(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1) * Φ w)
          = Φ w - (1 / p) * (‖w‖ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹) * Φ w - ‖w‖ ^ 2 * Φ w := by ring
        _ = Φ w - (1 / p) * (1 - δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹) * Φ w - ‖w‖ ^ 2 * Φ w := by
            rw [hfrac]
        _ = (1 - 1 / p) * Φ w + (1 / p) * E₁ w - E₂ w := by simp only [E₁, E₂]; ring
    have hnorm_eq_symm1 : eLpNorm (wirtingerZ (lehtoTestConj p δ)) (ENNReal.ofReal p) volume =
        eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume :=
      eLpNorm_congr_ae (Eventually.of_forall fun w => by rw [hzw2, hzbw1])
    have hnorm_eq_symm2 : eLpNorm (wirtingerZBar (lehtoTestConj p δ)) (ENNReal.ofReal p) volume =
        eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume :=
      eLpNorm_congr_norm_ae hdzb2_2.aestronglyMeasurable hdz1_2.aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [hzbw2, hzw1, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj])
    have hM_nn : ∀ w, 0 ≤ Φ w := fun w => by unfold Φ lehtoPhi; positivity
    have hE1_nn : ∀ w, 0 ≤ E₁ w := fun w => mul_nonneg (by positivity) (hM_nn w)
    have hE2_nn : ∀ w, 0 ≤ E₂ w := fun w => mul_nonneg (sq_nonneg _) (hM_nn w)
    have h1mp : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp0]; linarith
    have hlo1 : ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume ≤
        eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume +
          ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ := by
      have hpt : ∀ w, ‖((1 / p) • Φ) w‖ ≤
          ‖wirtingerZ (lehtoTest p δ) w‖ + ‖((1 / p) • E₁) w‖ := by
        intro w
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hM_nn w)),
          Real.norm_of_nonneg (mul_nonneg (by positivity) (hE1_nn w)), hnorm_dz1 w]
        linarith [hE2_nn w]
      calc ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume
          = eLpNorm ((1 / p) • Φ) (ENNReal.ofReal p) volume := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
        _ ≤ eLpNorm (fun w => ‖wirtingerZ (lehtoTest p δ) w‖ + ‖((1 / p) • E₁) w‖)
              (ENNReal.ofReal p) volume :=
            eLpNorm_mono_real ((hΦ_cont δ hδ).const_smul (1 / p)).aestronglyMeasurable hpt
        _ ≤ eLpNorm (fun w => ‖wirtingerZ (lehtoTest p δ) w‖) (ENNReal.ofReal p) volume +
              eLpNorm (fun w => ‖((1 / p) • E₁) w‖) (ENNReal.ofReal p) volume :=
            eLpNorm_add_le h1p
        _ = eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume +
              ENNReal.ofReal (1 / p) * eLpNorm E₁ (ENNReal.ofReal p) volume := by
            rw [eLpNorm_norm _ hdz1_2.aestronglyMeasurable,
              eLpNorm_norm _ (hE1_cont.const_smul (1 / p)).aestronglyMeasurable,
              eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
        _ ≤ eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume +
              ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hE1_eLp δ hδ) zero_le)
    have hhi1 : eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume +
          ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ + ENNReal.ofReal C₂ := by
      have hpt : ∀ w, ‖wirtingerZBar (lehtoTest p δ) w‖ ≤
          (‖((1 - 1 / p) • Φ) w‖ + ‖((1 / p) • E₁) w‖) + ‖E₂ w‖ := by
        intro w
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hnorm_dzb1 w, Real.norm_of_nonneg (mul_nonneg h1mp (hM_nn w)),
          Real.norm_of_nonneg (mul_nonneg (by positivity) (hE1_nn w)),
          Real.norm_of_nonneg (hE2_nn w)]
        exact (abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add
            (le_of_eq (abs_of_nonneg (mul_nonneg h1mp (hM_nn w))))
            (le_of_eq (abs_of_nonneg (mul_nonneg (by positivity) (hE1_nn w))))))
          (le_of_eq (abs_of_nonneg (hE2_nn w))))
      have htri : eLpNorm (fun w => (‖((1 - 1 / p) • Φ) w‖ + ‖((1 / p) • E₁) w‖) + ‖E₂ w‖)
            (ENNReal.ofReal p) volume ≤
          eLpNorm (fun w => ‖((1 - 1 / p) • Φ) w‖) (ENNReal.ofReal p) volume +
            eLpNorm (fun w => ‖((1 / p) • E₁) w‖) (ENNReal.ofReal p) volume +
            eLpNorm (fun w => ‖E₂ w‖) (ENNReal.ofReal p) volume :=
        (eLpNorm_add_le h1p).trans (add_le_add (eLpNorm_add_le h1p) le_rfl)
      calc eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume
          ≤ eLpNorm (fun w => (‖((1 - 1 / p) • Φ) w‖ + ‖((1 / p) • E₁) w‖) + ‖E₂ w‖)
              (ENNReal.ofReal p) volume := eLpNorm_mono_real hdzb1_2.aestronglyMeasurable hpt
        _ ≤ eLpNorm (fun w => ‖((1 - 1 / p) • Φ) w‖) (ENNReal.ofReal p) volume +
              eLpNorm (fun w => ‖((1 / p) • E₁) w‖) (ENNReal.ofReal p) volume +
              eLpNorm (fun w => ‖E₂ w‖) (ENNReal.ofReal p) volume := htri
        _ = ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume +
              ENNReal.ofReal (1 / p) * eLpNorm E₁ (ENNReal.ofReal p) volume +
              eLpNorm E₂ (ENNReal.ofReal p) volume := by
            rw [eLpNorm_norm _ ((hΦ_cont δ hδ).const_smul (1 - 1 / p)).aestronglyMeasurable,
              eLpNorm_norm _ (hE1_cont.const_smul (1 / p)).aestronglyMeasurable,
              eLpNorm_norm _ hE2_cont.aestronglyMeasurable,
              eLpNorm_const_smul, eLpNorm_const_smul,
              Real.eNorm_eq_ofReal h1mp, Real.eNorm_eq_ofReal (by positivity)]
        _ ≤ ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume +
              ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ + ENNReal.ofReal C₂ :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hE1_eLp δ hδ) zero_le))
              (hE2_eLp δ hδ)
    have hlo2 : ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume ≤
        eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume + ENNReal.ofReal C₂ := by
      have hpt : ∀ w, ‖((1 - 1 / p) • Φ) w‖ ≤ ‖wirtingerZBar (lehtoTest p δ) w‖ + ‖E₂ w‖ := by
        intro w
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Real.norm_of_nonneg (mul_nonneg h1mp (hM_nn w)), Real.norm_of_nonneg (hE2_nn w),
          hnorm_dzb1 w]
        have h := le_abs_self ((1 - 1 / p) * Φ w + (1 / p) * E₁ w - E₂ w)
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / p) (hE1_nn w)]
      calc ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume
          = eLpNorm ((1 - 1 / p) • Φ) (ENNReal.ofReal p) volume := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal h1mp]
        _ ≤ eLpNorm (fun w => ‖wirtingerZBar (lehtoTest p δ) w‖ + ‖E₂ w‖)
              (ENNReal.ofReal p) volume :=
            eLpNorm_mono_real ((hΦ_cont δ hδ).const_smul (1 - 1 / p)).aestronglyMeasurable hpt
        _ ≤ eLpNorm (fun w => ‖wirtingerZBar (lehtoTest p δ) w‖) (ENNReal.ofReal p) volume +
              eLpNorm (fun w => ‖E₂ w‖) (ENNReal.ofReal p) volume :=
            eLpNorm_add_le h1p
        _ = eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume +
              eLpNorm E₂ (ENNReal.ofReal p) volume := by
            rw [eLpNorm_norm _ hdzb1_2.aestronglyMeasurable,
              eLpNorm_norm _ hE2_cont.aestronglyMeasurable]
        _ ≤ eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume + ENNReal.ofReal C₂ :=
            add_le_add le_rfl (hE2_eLp δ hδ)
    have hhi2 : eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume + ENNReal.ofReal C₂ := by
      have hpt : ∀ w, ‖wirtingerZ (lehtoTest p δ) w‖ ≤ ‖((1 / p) • Φ) w‖ + ‖E₂ w‖ := by
        intro w
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hnorm_dz1 w, Real.norm_of_nonneg (mul_nonneg (by positivity) (hM_nn w)),
          Real.norm_of_nonneg (hE2_nn w)]
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / p) (hE1_nn w)]
      calc eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume
          ≤ eLpNorm (fun w => ‖((1 / p) • Φ) w‖ + ‖E₂ w‖) (ENNReal.ofReal p) volume :=
            eLpNorm_mono_real hdz1_2.aestronglyMeasurable hpt
        _ ≤ eLpNorm (fun w => ‖((1 / p) • Φ) w‖) (ENNReal.ofReal p) volume +
              eLpNorm (fun w => ‖E₂ w‖) (ENNReal.ofReal p) volume :=
            eLpNorm_add_le h1p
        _ = ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume +
              eLpNorm E₂ (ENNReal.ofReal p) volume := by
            rw [eLpNorm_norm _ ((hΦ_cont δ hδ).const_smul (1 / p)).aestronglyMeasurable,
              eLpNorm_norm _ hE2_cont.aestronglyMeasurable,
              eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
        _ ≤ ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume + ENNReal.ofReal C₂ :=
            add_le_add le_rfl (hE2_eLp δ hδ)
    have hMfin := hM_fin δ hδ
    set M : ℝ := (eLpNorm Φ (ENNReal.ofReal p) volume).toReal
    have hM_eq : eLpNorm Φ (ENNReal.ofReal p) volume = ENNReal.ofReal M :=
      (ENNReal.ofReal_toReal hMfin).symm
    have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
    constructor
    · have hcomb : ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume +
              ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ + ENNReal.ofReal C₂) +
            ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ :=
        hlo1.trans (add_le_add (hbound1.trans (mul_le_mul_of_nonneg_left hhi1 zero_le)) le_rfl)
      rw [hM_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h1mp,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg h1mp hM_nonneg) (by positivity),
        ← ENNReal.ofReal_add (by positivity) hC₂_nonneg,
        ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_add (by positivity) (by positivity)] at hcomb
      have hR := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb
      linarith
    · have hcomb : ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume + ENNReal.ofReal C₂) +
            ENNReal.ofReal C₂ := by
        rw [← hnorm_eq_symm1] at hlo2
        rw [hnorm_eq_symm2] at hbound2
        exact hlo2.trans (add_le_add (hbound2.trans (mul_le_mul_of_nonneg_left hhi2 zero_le))
          le_rfl)
      rw [hM_eq, ← ENNReal.ofReal_mul h1mp, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) hC₂_nonneg,
        ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_add (by positivity) hC₂_nonneg] at hcomb
      have hR := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb
      linarith
  have hbound_inv : 1 / (p - 1) ≤ C := by
    by_contra hlt
    push Not at hlt
    set gap : ℝ := 1 / p - C * (1 - 1 / p)
    have hgap : 0 < gap := by
      have h1 : C * (p - 1) < 1 := by rwa [lt_div_iff₀ hp1] at hlt
      have h2 : gap = (1 - C * (p - 1)) / p := by dsimp only [gap]; field_simp [hp0.ne']
      rw [h2]; exact div_pos (by linarith) hp0
    set B : ℝ := (C * ((1 / p) * C₁ + C₂) + (1 / p) * C₁) / gap + 1
    obtain ⟨δ, hδ, hδB⟩ := hM_blowup B
    have hMge : B ≤ (eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume).toReal := by
      have h := ENNReal.toReal_mono (hM_fin δ hδ) hδB
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hI := (hInequalities δ hδ).1
    have h1 : gap * (eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume).toReal ≤
        C * ((1 / p) * C₁ + C₂) + (1 / p) * C₁ := by dsimp [gap]; linarith
    have h2 : gap * B > C * ((1 / p) * C₁ + C₂) + (1 / p) * C₁ := by
      dsimp [B]; rw [mul_add, mul_div_cancel₀ _ hgap.ne']; linarith
    nlinarith
  have hbound_lin : p - 1 ≤ C := by
    by_contra hlt
    push Not at hlt
    set gap : ℝ := (1 - 1 / p) - C * (1 / p)
    have hgap : 0 < gap := by
      have h2 : gap = (p - 1 - C) / p := by dsimp only [gap]; field_simp [hp0.ne']
      rw [h2]; exact div_pos (by linarith) hp0
    set B : ℝ := ((C + 1) * C₂) / gap + 1
    obtain ⟨δ, hδ, hδB⟩ := hM_blowup B
    have hMge : B ≤ (eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume).toReal := by
      have h := ENNReal.toReal_mono (hM_fin δ hδ) hδB
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hI := (hInequalities δ hδ).2
    have h1 : gap * (eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume).toReal ≤ (C + 1) * C₂ := by
      dsimp [gap]; linarith
    have h2 : gap * B > (C + 1) * C₂ := by
      dsimp [B]; rw [mul_add, mul_div_cancel₀ _ hgap.ne']; linarith
    nlinarith
  rw [pstar, ← max_sub_sub_right]
  refine max_le hbound_lin ?_
  have heq : p / (p - 1) - 1 = 1 / (p - 1) := by
    have hne : p - 1 ≠ 0 := hp1.ne'; field_simp; ring
  rw [heq]; exact hbound_inv


/- Lehto's sharp lower bound: `p* - 1 ≤ beurlingNorm p` for every `p > 1`. Re-exported as
`MathlibExt.Analysis.BeurlingAhlforsWanted.lehtoLowerBound_wanted` in
`MathlibExt.Analysis.BeurlingAhlforsBounds`. -/
private theorem lehtoLowerBound : ∀ p : ℝ, 1 < p → pstar p - 1 ≤ beurlingNorm p := by
  intro p hp
  rw [beurlingNorm]
  obtain ⟨C₀, hC₀, hB₀⟩ := exists_isBound hp
  refine le_csInf ⟨C₀, hC₀, hB₀⟩ ?_
  rintro C ⟨hC, hB⟩
  exact pstar_sub_one_le_of_isBound hp hC hB

end MathlibExt.Analysis.BeurlingAhlforsL2Lehto
