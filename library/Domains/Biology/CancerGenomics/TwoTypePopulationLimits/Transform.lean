/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Split
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The one-founder Laplace transform

The first lifetime turns the smoothing equation into a tail integral along a decaying
exponential. The reciprocal of the defect from one satisfies a linear equation. Its boundary
condition at infinity comes from the first moment.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open MathlibExt.Biology.Biophysics.CompartmentKinetics
open scoped unitInterval

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree

local notation "Ω" => BirthDeathTumourTree.Noise
local notation "P" => BirthDeathTumourTree.noiseLaw 0

variable {b d s : ℝ}

private def test (b d s t : ℝ) (w : Ω) : ℝ :=
  exp (-(s * exp (-(b - d) * t) * value 1 b d w))

private def H (b d s t : ℝ) : ℝ := ∫ w, test b d s t w ∂P

private theorem test_meas (b d s t : ℝ) : Measurable (test b d s t) := by
  unfold test
  exact (measurable_const.mul (measurable_value 1 b d)).neg.exp

private theorem test_bound (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) (hs : 0 < s) (t : ℝ) :
    ∀ᵐ w ∂P, ‖test b d s t w‖ ≤ 1 := by
  filter_upwards [initial_limit 1 hb hd hr] with w hw
  rw [test, norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (by positivity) hw.2.1)

private theorem H_continuous (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) (hs : 0 < s) :
    Continuous (H b d s) := by
  exact continuous_of_dominated (F := test b d s)
    (fun t ↦ (test_meas b d s t).aestronglyMeasurable) (test_bound hb hd hr hs)
    (integrable_const 1) (Eventually.of_forall fun _ ↦ by unfold test; fun_prop)

private theorem H_bounds (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) (hs : 0 < s) (t : ℝ) :
    0 ≤ H b d s t ∧ H b d s t < 1 := by
  have hi := (integrable_const (μ := P) 1).mono'
    (test_meas b d s t).aestronglyMeasurable (test_bound hb hd hr hs t)
  have hn : 0 ≤ᵐ[P] (fun w ↦ 1 - test b d s t w) := by
    filter_upwards [test_bound hb hd hr hs t] with w hw
    exact sub_nonneg.mpr ((le_abs_self _).trans hw)
  have hj : Integrable (fun w ↦ 1 - test b d s t w) P := (integrable_const 1).sub hi
  have hp : 0 < ∫ w, 1 - test b d s t w ∂P := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun he ↦ ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hj).mp he.symm
    have h0 : value 1 b d =ᵐ[P] fun _ ↦ 0 := by
      filter_upwards [hz] with w hw
      change 1 - exp (-(s * exp (-(b - d) * t) * value 1 b d w)) = 0 at hw
      have heq := (Real.exp_eq_one_iff _).mp (sub_eq_zero.mp hw).symm
      exact (mul_eq_zero.mp (neg_eq_zero.mp heq)).resolve_left (by positivity)
    have hm := (value_mean 1 hb hd hr).2
    rw [integral_congr_ae h0, integral_zero, Nat.cast_one] at hm
    exact zero_ne_one hm
  rw [integral_sub (integrable_const 1) hi, integral_const, probReal_univ, one_smul] at hp
  exact ⟨integral_nonneg fun _ ↦ (exp_pos _).le, sub_pos.mp hp⟩

private theorem H_mean (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) (hs : 0 < s) :
    Tendsto (fun t ↦ (1 - H b d s t) / exp (-(b - d) * t)) atTop (𝓝 s) := by
  let e := fun t ↦ exp (-(b - d) * t)
  let F := fun t w ↦ (1 - test b d s t w) / e t
  obtain ⟨hi, he⟩ := value_mean 1 hb hd hr
  have hlim (w : Ω) : Tendsto (fun t ↦ F t w) atTop (𝓝 (s * value 1 b d w)) := by
    let a := s * value 1 b d w
    have hg : HasDerivAt (fun y ↦ 1 - exp (-(a * y))) a 0 := by
      apply (((hasDerivAt_id' (0 : ℝ)).const_mul a).neg.exp.const_sub 1).congr_deriv
      simp
    have ht : Tendsto e atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_exp_neg_mul hr, Eventually.of_forall fun _ ↦ (exp_pos _).ne'⟩
    apply (hg.tendsto_slope_zero.comp ht).congr
    intro t
    simp only [Function.comp_apply, F, test, e, a, smul_eq_mul, zero_add, mul_zero, zero_mul,
      neg_zero, exp_zero, sub_self, sub_zero, div_eq_inv_mul, mul_right_comm s (value 1 b d w)]
  have h : Tendsto (fun t ↦ ∫ w, F t w ∂P) atTop (𝓝 (∫ w, s * value 1 b d w ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ s * value 1 b d w)
      (Eventually.of_forall fun t ↦ ((measurable_const.sub (test_meas b d s t)).div_const
        (e t)).aestronglyMeasurable) ?_ (hi.const_mul s) (Eventually.of_forall hlim)
    refine Eventually.of_forall fun t ↦ ?_
    filter_upwards [test_bound hb hd hr hs t] with w hw
    have hp : 0 < e t := exp_pos _
    have hn := sub_nonneg.mpr ((le_abs_self _).trans hw)
    rw [norm_eq_abs, abs_of_nonneg (div_nonneg hn hp.le), div_le_iff₀ hp]
    unfold test e
    linarith [add_one_le_exp (-(s * exp (-(b - d) * t) * value 1 b d w))]
  rw [integral_const_mul, he, Nat.cast_one, mul_one] at h
  apply h.congr
  intro t
  have hi' := (integrable_const (μ := P) 1).mono'
    (test_meas b d s t).aestronglyMeasurable (test_bound hb hd hr hs t)
  unfold F H e
  rw [integral_div, integral_sub (integrable_const 1) hi', integral_const, probReal_univ, one_smul]

private theorem average_mark (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (a : ℝ) :
    (∫ z : I × ℕ, (if (z.1 : ℝ) < b / (b + d) then a else 1)
      ∂(volume.prod (poissonMeasure 0))) = (d + b * a) / (b + d) := by
  let B := {v : I | (v : ℝ) < b / (b + d)}
  have hm : MeasurableSet B := measurableSet_lt measurable_subtype_coe measurable_const
  have he : (fun v : I ↦ if (v : ℝ) < b / (b + d) then a else 1) =
      fun v ↦ 1 + B.indicator (fun _ ↦ a - 1) v := by
    ext v
    by_cases h : (v : ℝ) < b / (b + d) <;> simp [h, B, indicator]
  rw [integral_fun_fst (fun v : I ↦ if (v : ℝ) < b / (b + d) then a else 1),
    probReal_univ, one_smul, he, integral_add (integrable_const _)
      ((integrable_const _).indicator hm), integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hm, smul_eq_mul,
    show volume.real B = b / (b + d) from mark_prob hb hd hg true]
  field_simp
  ring

private theorem H_split (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) (hs : 0 < s) (t : ℝ) :
    H b d s t = ∫ y : CellNoise, (if (y.2.1 : ℝ) < b / (b + d) then
      H b d s (t + -log (y.1 : ℝ) / (b + d)) ^ 2 else 1) ∂cellLaw 0 := by
  let T := fun y : CellNoise ↦ t + -log (y.1 : ℝ) / (b + d)
  let F := fun z : CellNoise × Ω × Ω ↦ if (z.1.2.1 : ℝ) < b / (b + d) then
    test b d s (T z.1) z.2.1 * test b d s (T z.1) z.2.2 else 1
  have hm : Measurable F := by
    have hv := measurable_value 1 b d
    unfold F test T
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) ?_ measurable_const
    fun_prop
  let Q := (cellLaw 0).prod ((P).prod P)
  have hi : Integrable F Q := by
    have ht : ∀ᵐ z ∂Q, 0 ≤ value 1 b d z.2.1 ∧ 0 ≤ value 1 b d z.2.2 := by
      have hv := (initial_limit 1 hb hd hr).mono fun _ h ↦ h.2.1
      have he : ∀ᵐ z ∂(P).prod P, 0 ≤ value 1 b d z.1 ∧ 0 ≤ value 1 b d z.2 :=
        (measurePreserving_fst.quasiMeasurePreserving.ae hv).and
          (measurePreserving_snd.quasiMeasurePreserving.ae hv)
      exact measurePreserving_snd.quasiMeasurePreserving.ae he
    apply (integrable_const (μ := Q) 1).mono' hm.aestronglyMeasurable
    filter_upwards [ht] with z hz
    unfold F test
    split_ifs
    · rw [norm_eq_abs, abs_of_pos (by positivity)]
      apply (mul_le_of_le_one_left (exp_pos _).le
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hz.1)))).trans
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hz.2))
    · simp
  have he : H b d s t = ∫ z, F z ∂Q := by
    rw [← split_law.hasLaw.integral_comp hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [value_split hb hd hr] with w hw
    simp only [test, hw, Function.comp_apply, F, T, lifetime]
    split_ifs
    · rw [← exp_add, mul_add (-(b - d)) t, exp_add (-(b - d) * t)]
      congr 1
      ring
    · simp
  rw [he, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with y
  unfold F
  by_cases hy : (y.2.1 : ℝ) < b / (b + d)
  · simp only [hy, ↓reduceIte]
    rw [integral_prod_mul (test b d s (T y)) (test b d s (T y)), pow_two]
    rfl
  · simp [hy]

private theorem H_integral (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) (hs : 0 < s) (t : ℝ) :
    H b d s t = ∫ x in Ioi (0 : ℝ), exp (-(b + d) * x) * (d + b * H b d s (t + x) ^ 2) := by
  have hg : 0 < b + d := by linarith
  have hc := H_continuous hb hd hr hs
  let F := fun y : CellNoise ↦ if (y.2.1 : ℝ) < b / (b + d) then
    H b d s (t + -log (y.1 : ℝ) / (b + d)) ^ 2 else 1
  have hi : Integrable F (cellLaw 0) := by
    have hm : Measurable F := by
      have := hc.measurable
      unfold F
      exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        ((hc.measurable.comp (by fun_prop)).pow_const 2) measurable_const
    refine Integrable.of_mem_Icc 0 1 hm.aemeasurable (Eventually.of_forall fun y ↦ ?_)
    unfold F
    split_ifs
    · obtain ⟨h₀, h₁⟩ := H_bounds hb hd hr hs (t + -log (y.1 : ℝ) / (b + d))
      exact ⟨sq_nonneg _, by nlinarith⟩
    · exact ⟨zero_le_one, le_rfl⟩
  let g := fun x ↦ (d + b * H b d s (t + x) ^ 2) / (b + d)
  have he : H b d s t = ∫ x, g x ∂expMeasure (b + d) := by
    rw [H_split hb hd hr hs, ← (hasLaw_negLog hg).integral_comp (f := g)
      (by unfold g; fun_prop)]
    change (∫ y, F y ∂(volume.prod (volume.prod (poissonMeasure 0)))) = _
    rw [integral_prod _ hi]
    exact integral_congr_ae (Eventually.of_forall fun v ↦
      average_mark hb hd hg (H b d s (t + -log (v : ℝ) / (b + d)) ^ 2))
  rw [he, integral_expMeasure_eq_setIntegral hg]
  apply integral_congr_ae
  filter_upwards with x
  unfold g
  rw [neg_mul]
  field_simp

private theorem H_tail (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) (hs : 0 < s) (t : ℝ) :
    exp (-(b + d) * t) * H b d s t =
      ∫ u in Ioi t, exp (-(b + d) * u) * (d + b * H b d s u ^ 2) := by
  let g := fun u ↦ exp (-(b + d) * u) * (d + b * H b d s u ^ 2)
  have he : (∫ u in Ioi t, g u) = ∫ x in Ioi (0 : ℝ), g (t + x) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self ((Ioi t).indicator g) t]
    simp [indicator]
  rw [he, H_integral hb hd hr hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [g, mul_add (-(b + d)) t, exp_add, mul_assoc]

private theorem H_deriv (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) (hs : 0 < s) (t : ℝ) :
    HasDerivAt (fun u ↦ 1 - H b d s u)
      (-(b - d) * (1 - H b d s t) + b * (1 - H b d s t) ^ 2) t := by
  let g := fun u ↦ exp (-(b + d) * u) * (d + b * H b d s u ^ 2)
  have hc := H_continuous hb hd hr hs
  have hm : Continuous g := by unfold g; fun_prop
  have hg (a : ℝ) : IntegrableOn g (Ioi a) := by
    have hn : -(b + d) < 0 := by linarith
    apply ((integrableOn_exp_mul_Ioi hn a).mul_const (d + b)).mono' hm.aestronglyMeasurable
    refine Eventually.of_forall fun u ↦ ?_
    obtain ⟨h₀, h₁⟩ := H_bounds hb hd hr hs u
    dsimp only [g]
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq : H b d s u ^ 2 ≤ 1 := by nlinarith
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_right hb hsq))
      (exp_pos _).le
  let e := fun u ↦ exp (-(b + d) * u)
  have he : HasDerivAt (fun u ↦ e u * H b d s u) (-g t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable 0 t)
      (hm.stronglyMeasurableAtFilter _ _) hm.continuousAt
    apply (h.const_sub (∫ x in Ioi (0 : ℝ), g x)).congr_of_eventuallyEq
    filter_upwards with u
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hg 0) (hg u), sub_sub_cancel]
    exact H_tail hb hd hr hs u
  have hd' : HasDerivAt e (e t * (-(b + d) * 1)) t := ((hasDerivAt_id' t).const_mul _).exp
  have hn (x : ℝ) : e x ≠ 0 := (exp_pos _).ne'
  have h := (he.fun_div hd' (hn t)).const_sub 1
  simp only [mul_div_cancel_left₀ _ (hn _)] at h
  apply h.congr_deriv
  dsimp only [e, g]
  field_simp
  ring

private theorem reciprocal (b l : ℝ) (hl : 0 < l) (z : ℝ → ℝ) (t : ℝ) (hz : 0 < z t)
    (hd : HasDerivAt z (-l * z t + b * z t ^ 2) t) :
    HasDerivAt (fun u ↦ exp (-l * u) / z u - b / l * exp (-l * u)) 0 t := by
  have he := ((hasDerivAt_id' t).const_mul (-l)).exp
  apply ((he.fun_div hd hz.ne').sub (he.const_mul (b / l))).congr_deriv
  field_simp
  ring

private theorem identify (b l s : ℝ) (hb : 0 < b) (hl : 0 < l) (hs : 0 < s)
    (z : ℝ → ℝ) (hz : ∀ t, 0 < z t)
    (hd : ∀ t, HasDerivAt z (-l * z t + b * z t ^ 2) t)
    (hmean : Tendsto (fun t ↦ z t / exp (-l * t)) atTop (𝓝 s)) :
    z 0 = s * (l / b) / (s + l / b) := by
  let F := fun t ↦ exp (-l * t) / z t - b / l * exp (-l * t)
  have he (x : ℝ) : HasDerivAt F 0 x := reciprocal b l hl z x (hz x) (hd x)
  have hc := is_const_of_deriv_eq_zero (f := F) (fun x ↦ (he x).differentiableAt)
    (fun x ↦ (he x).deriv)
  have ht : Tendsto F atTop (𝓝 s⁻¹) := by
    simpa only [F, inv_div, mul_zero, sub_zero] using
      (hmean.inv₀ hs.ne').sub ((tendsto_exp_neg_mul hl).const_mul (b / l))
  have hf : F 0 = s⁻¹ := tendsto_nhds_unique (tendsto_const_nhds.congr (hc 0)) ht
  simp only [F, mul_zero, exp_zero, mul_one] at hf
  have hp := hz 0
  field_simp at hf ⊢
  nlinarith

/-- For nonnegative rates with positive growth, the one-founder limit has Laplace transform
`1 - s p / (s + p)` at each `s > 0`, where `p = (b - d) / b`. -/
public theorem value_laplace (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) (hs : 0 < s) :
    (∫ w, exp (-(s * value 1 b d w)) ∂P) = 1 - s * ((b - d) / b) / (s + (b - d) / b) := by
  have he := identify b (b - d) s (by linarith) hr hs (fun t ↦ 1 - H b d s t)
    (fun t ↦ sub_pos.mpr (H_bounds hb hd hr hs t).2) (H_deriv hb hd hr hs) (H_mean hb hd hr hs)
  rw [← he, sub_sub_cancel]
  simp [H, test]

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
