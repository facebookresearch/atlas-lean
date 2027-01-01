/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
public import Domains.Biology.PopulationGenetics.Diffusion.SubstitutionalLoad
public import Mathlib.MeasureTheory.Measure.WithDensity
import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expected total substitutional load and load per substitution -/

@[expose] public section

open Set MeasureTheory Filter Topology Real ProbabilityTheory
open scoped NNReal ENNReal
open MathlibExt.Biology.PopulationGenetics.Diffusion
open Domains.Biology.PopulationGenetics.Diffusion
open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep

noncomputable section
namespace TotalLoad

/-! ## Smooth tests for the time spent in the interior -/

-- The squared arguments keep the logarithms smooth on the whole real line.
private def slope (ε x : ℝ) := log (x ^ 2 + ε) - log ((1 - x) ^ 2 + ε)

private def test (α h ε x : ℝ) :=
  ∫ y in (0 : ℝ)..x, sweepScaleDensity α h y * slope ε y

private def rate (α h ε x : ℝ) :=
  sweepScaleDensity α h x * (x * (1 - x)) *
    (x / (x ^ 2 + ε) + (1 - x) / ((1 - x) ^ 2 + ε))

private theorem smooth_slope {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (slope ε) := by
  exact ((show ContDiff ℝ 1 fun x : ℝ => x ^ 2 + ε by fun_prop).log
    (fun x => by positivity)).sub
      ((show ContDiff ℝ 1 fun x : ℝ => (1 - x) ^ 2 + ε by fun_prop).log
        (fun x => by positivity))

private theorem test_deriv (α h : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (test α h ε) (sweepScaleDensity α h x * slope ε x) x :=
  (((continuous_sweepScaleDensity α h).mul (smooth_slope hε).continuous).integral_hasStrictDerivAt
    0 x).hasDerivAt

private theorem smooth_test (α h : ℝ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (test α h ε) := by
  have hd : deriv (test α h ε) = fun x => sweepScaleDensity α h x * slope ε x :=
    funext fun x => (test_deriv α h hε x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, hd]
  exact ⟨fun x => (test_deriv α h hε x).differentiableAt, by simp,
    (show ContDiff ℝ 1 (sweepScaleDensity α h) by unfold sweepScaleDensity; fun_prop).mul
      (smooth_slope hε)⟩

private theorem test_generator (α h : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    diffusionGenerator (sweepDrift α h) (fun y => y * (1 - y)) (test α h ε) x =
      rate α h ε x := by
  have hd : deriv (test α h ε) = fun x => sweepScaleDensity α h x * slope ε x :=
    funext fun x => (test_deriv α h hε x).deriv
  have hD := ((((hasDerivAt_id' x).const_mul (2 * h * α)).add
    ((hasDerivAt_pow 2 x).const_mul (α * (1 - 2 * h)))).neg.exp)
  have ha := ((hasDerivAt_pow 2 x).add_const ε).log (by positivity)
  have hb := ((((hasDerivAt_id' x).const_sub 1).pow 2).add_const ε).log
    (show (1 - x) ^ 2 + ε ≠ 0 by positivity)
  have hd₂ := (hD.mul (ha.sub hb)).deriv
  simp only [Pi.mul_def, Pi.add_apply, Pi.neg_apply, Pi.sub_def, Pi.pow_apply] at hd₂
  rw [diffusionGenerator, hd]
  unfold rate sweepScaleDensity slope sweepDrift
  rw [hd₂]
  push_cast
  ring

private theorem rate_limit (α h : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => rate α h (1 / ((n : ℝ) + 1)) x) atTop
      (𝓝 ((Ioo (0 : ℝ) 1).indicator (sweepScaleDensity α h) x)) := by
  rcases hx.1.eq_or_lt with h0 | h0
  · simp [← h0, rate]
  rcases hx.2.eq_or_lt with h1 | h1
  · simp [h1, rate]
  rw [indicator_of_mem (show x ∈ Ioo (0 : ℝ) 1 from ⟨h0, h1⟩)]
  have hp := sub_pos.mpr h1
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ha := (tendsto_const_nhds (x := x)).div (ht.const_add (x ^ 2)) (by positivity)
  have hb := (tendsto_const_nhds (x := 1 - x)).div (ht.const_add ((1 - x) ^ 2)) (by positivity)
  have he : sweepScaleDensity α h x * (x * (1 - x)) *
      (x / (x ^ 2 + 0) + (1 - x) / ((1 - x) ^ 2 + 0)) = sweepScaleDensity α h x := by
    simp only [add_zero]
    field_simp
    ring
  exact he ▸ (ha.add hb).const_mul (sweepScaleDensity α h x * (x * (1 - x)))

private theorem log_bound {x ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    |log (x ^ 2 + ε)| ≤ 1 + 2 * |log x| := by
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hε, hε'⟩ := hε
  have hlo := Real.log_le_log (sq_pos_of_pos hx) (le_add_of_nonneg_right hε.le)
  rw [Real.log_pow, Nat.cast_ofNat] at hlo
  have hhi := Real.log_le_sub_one_of_pos (show 0 < x ^ 2 + ε by positivity)
  exact abs_le.mpr ⟨by linarith [neg_le_abs (log x)], by
    nlinarith [abs_nonneg (log x), mul_nonneg hx.le (sub_nonneg.mpr hx'.le)]⟩

private theorem test_bound (α h : ℝ) :
    ∃ C, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, ‖test α h ε x‖ ≤ C := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_sweepScaleDensity α h).continuousOn (s := Icc (0 : ℝ) 1))
  have hl : IntervalIntegrable log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hr : IntervalIntegrable (fun y => log (1 - y)) volume (0 : ℝ) 1 := by
    simpa using (hl.comp_sub_left 1).symm
  let b (y : ℝ) := B * ((1 + 2 * |log y|) + (1 + 2 * |log (1 - y)|))
  have hb : IntervalIntegrable b volume 0 1 :=
    ((intervalIntegrable_const.add (hl.abs.const_mul 2)).add
      (intervalIntegrable_const.add (hr.abs.const_mul 2))).const_mul B
  refine ⟨∫ y in (0 : ℝ)..1, b y, fun ε hε x hx => ?_⟩
  have hi := ((continuous_sweepScaleDensity α h).mul (smooth_slope hε.1).continuous).norm
  refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
    ((intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (ae_of_all _ fun _ => norm_nonneg _) (hi.intervalIntegrable 0 1)).trans ?_)
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hi.intervalIntegrable 0 1)
    hb fun y hy => ?_
  have hy' : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hy.2, sub_lt_self _ hy.1⟩
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (slope ε y)]
  exact mul_le_mul (hB y (Ioo_subset_Icc_self hy))
    ((abs_sub _ _).trans (add_le_add (log_bound hy hε) (log_bound hy' hε)))
    (abs_nonneg _) ((norm_nonneg _).trans (hB y (Ioo_subset_Icc_self hy)))

/-! ## Occupation before absorption -/

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {α h : ℝ}

private theorem path_measurable (hX : IsWrightFisherDriftSolution (sweepDrift α h) ℱ μ X)
    (t : ℝ≥0) : Measurable (X t) := ((hX.2.2.1 t).mono (ℱ.le t)).measurable

private theorem joint_measurable (hX : IsWrightFisherDriftSolution (sweepDrift α h) ℱ μ X) :
    Measurable (fun z : Ω × ℝ => X z.2.toNNReal z.1) :=
  (measurable_uncurry_of_continuous_of_measurable hX.2.1 (path_measurable hX)).comp
    (measurable_snd.real_toNNReal.prodMk measurable_fst)

private def truncated (α h ε : ℝ) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (z : Ω × ℝ) : ℝ :=
  (Ioc (0 : ℝ) T).indicator (fun t => rate α h ε (X t.toNNReal z.1)) z.2

variable [IsProbabilityMeasure μ]

private theorem truncated_int (hX : IsWrightFisherDriftSolution (sweepDrift α h) ℱ μ X)
    {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    Integrable (truncated α h ε X T) (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hc : Continuous (rate α h ε) := by
    unfold rate sweepScaleDensity
    fun_prop (disch := intro x; positivity)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0 : ℝ) 1))
  have hi : IntegrableOn (fun _ : ℝ => B) (Ioc (0 : ℝ) T) (volume.restrict (Ioi 0)) := by
    rw [IntegrableOn, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
    exact integrableOn_const measure_Ioc_lt_top.ne
  have hm : Measurable (truncated α h ε X T) := by
    unfold truncated
    simp only [indicator]
    exact ((hc.measurable.comp (joint_measurable hX)).ite
      (measurable_snd measurableSet_Ioc) measurable_const)
  refine ((hi.integrable_indicator measurableSet_Ioc).comp_snd μ).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  by_cases hz : z.2 ∈ Ioc (0 : ℝ) T
  · simpa only [truncated, indicator_of_mem hz] using hB _ (hX.1 z.2.toNNReal z.1)
  · simp [truncated, hz]

-- At the fixed time T the expected integrated generator is the expected change of test.
private theorem truncated_bound (hX : IsWrightFisherDriftSolution (sweepDrift α h) ℱ μ X)
    {ε C : ℝ} (hε : 0 < ε) (hC : ∀ x ∈ Icc (0 : ℝ) 1, ‖test α h ε x‖ ≤ C) (T : ℝ≥0) :
    (∫ z, ‖truncated α h ε X T z‖ ∂μ.prod (volume.restrict (Ioi (0 : ℝ)))) ≤ C + C := by
  have hp (z : Ω × ℝ) : 0 ≤ truncated α h ε X T z := by
    apply indicator_nonneg
    intro t _
    obtain ⟨hx, hy⟩ := hX.1 t.toNNReal z.1
    have := sub_nonneg.mpr hy
    unfold rate sweepScaleDensity
    positivity
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hp _)]
  have hi := truncated_int hX hε T
  have ht (ω : Ω) : (∫ t in Ioi (0 : ℝ), truncated α h ε X T (ω, t)) =
      ∫ t in (0 : ℝ)..T, diffusionGenerator (sweepDrift α h) (fun y => y * (1 - y))
        (test α h ε) (X t.toNNReal ω) := by
    simp only [truncated, test_generator α h hε, intervalIntegral.integral_of_le T.coe_nonneg]
    rw [integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  have hm := (hX.2.2.2 _ (smooth_test α h hε)).setIntegral_eq (zero_le (a := T))
    MeasurableSet.univ
  simp only [setIntegral_univ, NNReal.coe_zero, intervalIntegral.integral_same, sub_self,
    integral_zero, ← ht] at hm
  have hd : Integrable (fun ω => test α h ε (X T ω) - test α h ε (X 0 ω)) μ := by
    have hmeas (t : ℝ≥0) := (smooth_test α h hε).continuous.measurable.comp (path_measurable hX t)
    exact Integrable.of_bound ((hmeas T).sub (hmeas 0)).aestronglyMeasurable (C + C)
      (ae_of_all _ fun ω => (norm_sub_le _ _).trans
        (add_le_add (hC _ (hX.1 T ω)) (hC _ (hX.1 0 ω))))
  rw [integral_sub hd hi.integral_prod_left] at hm
  rw [integral_prod _ hi, ← sub_eq_zero.mp hm.symm]
  have hbound := integral_mono hd (integrable_const (C + C)) (fun ω =>
    (le_abs_self _).trans ((norm_sub_le _ _).trans
      (add_le_add (hC _ (hX.1 T ω)) (hC _ (hX.1 0 ω)))))
  simpa using hbound

private theorem occupation_density (hX : IsWrightFisherDriftSolution (sweepDrift α h) ℱ μ X) :
    Integrable (fun z : Ω × ℝ =>
      (Ioo (0 : ℝ) 1).indicator (sweepScaleDensity α h) (X z.2.toNNReal z.1))
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let m := μ.prod (volume.restrict (Ioi (0 : ℝ)))
  let F (n : ℕ) := truncated α h (1 / ((n : ℝ) + 1)) X n
  let g (z : Ω × ℝ) := (Ioo (0 : ℝ) 1).indicator (sweepScaleDensity α h) (X z.2.toNNReal z.1)
  have hi (n : ℕ) : Integrable (F n) m := truncated_int hX (by positivity) _
  have hlim : ∀ᵐ z ∂m, Tendsto (fun n => F n z) atTop (𝓝 (g z)) := by
    have ht : ∀ᵐ z ∂m, z.2 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ht] with z hz
    refine (rate_limit α h (hX.1 z.2.toNNReal z.1)).congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z.2)] with n hn
    symm
    exact indicator_of_mem (show z.2 ∈ Ioc (0 : ℝ) (n : ℝ≥0) from
      ⟨hz, by simpa using hn⟩) (fun t => rate α h (1 / ((n : ℝ) + 1)) (X t.toNNReal z.1))
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable)
    hlim, ?_⟩
  obtain ⟨C, hC⟩ := test_bound α h
  calc
    ∫⁻ z, ‖g z‖ₑ ∂m = ∫⁻ z, liminf (fun n => ‖F n z‖ₑ) atTop ∂m :=
      lintegral_congr_ae (hlim.mono fun _ hz => hz.eNorm.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ z, ‖F n z‖ₑ ∂m) atTop :=
      lintegral_liminf_le' fun n => (hi n).aemeasurable.eNorm
    _ ≤ ENNReal.ofReal (C + C) := by
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
      exact ENNReal.ofReal_le_ofReal (truncated_bound hX (by positivity)
        (hC _ ⟨by positivity, div_le_self zero_le_one (by simp)⟩) _)
    _ < ∞ := ENNReal.ofReal_lt_top

private theorem occupation (hX : IsWrightFisherDriftSolution (sweepDrift α h) ℱ μ X)
    {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : Ω × ℝ => (Ioo (0 : ℝ) 1).indicator f (X (a * z.2).toNNReal z.1))
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let F := (Ioo (0 : ℝ) 1).indicator f
  have hm : Measurable F := hf.measurable.indicator measurableSet_Ioo
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.div (continuous_sweepScaleDensity α h) (fun x => (exp_pos _).ne')).continuousOn
      (s := Icc (0 : ℝ) 1))
  have hi : Integrable (fun z : Ω × ℝ => F (X z.2.toNNReal z.1))
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine ((occupation_density hX).const_mul B).mono'
      (hm.comp (joint_measurable hX)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    let x := X z.2.toNNReal z.1
    change ‖(Ioo (0 : ℝ) 1).indicator f x‖ ≤ B * (Ioo (0 : ℝ) 1).indicator _ x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hd : 0 < sweepScaleDensity α h x := exp_pos _
      rw [indicator_of_mem hx, indicator_of_mem hx]
      have hb := hB x (Ioo_subset_Icc_self hx)
      rw [Pi.div_apply, norm_div, Real.norm_of_nonneg hd.le] at hb
      exact (div_le_iff₀ hd).mp hb
    · simp [hx]
  have hm' : Measurable (fun z : Ω × ℝ => F (X (a * z.2).toNNReal z.1)) :=
    hm.comp ((joint_measurable hX).comp
      (measurable_fst.prodMk (measurable_snd.const_mul a)))
  refine (integrable_prod_iff' hm'.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Icc (0 : ℝ) 1))
    refine Integrable.of_bound
      (hm.comp (path_measurable hX (a * t).toNNReal)).aestronglyMeasurable C
      (ae_of_all _ fun ω => ?_)
    exact (norm_indicator_le_norm_self f _).trans (hC _ (hX.1 (a * t).toNNReal ω))
  · exact (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ => ∫ ω, ‖F (X t.toNNReal ω)‖ ∂μ) 0 ha).mpr
        (by rw [mul_zero]; exact hi.integral_norm_prod_right)

-- At a fixed positive time only the law on the open interval contributes.
private theorem marginal {Y : Ω → ℝ} (hY : Measurable Y) {f ρ : ℝ → ℝ}
    (hf : Continuous f) (hρ : Measurable ρ) (hn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ ρ x)
    (hlaw : (μ.map Y).restrict (Ioo (0 : ℝ) 1) =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (ρ x))) :
    IntegrableOn (fun x => f x * ρ x) (Ioo (0 : ℝ) 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, f x * ρ x) = ∫ ω, (Ioo (0 : ℝ) 1).indicator f (Y ω) ∂μ := by
  have he : (fun x => (ENNReal.ofReal (ρ x)).toReal • f x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x => f x * ρ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [ENNReal.toReal_ofReal (hn x hx), smul_eq_mul, mul_comm]
  have ht : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ENNReal.ofReal (ρ x) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  constructor
  · have hi : IntegrableOn f (Ioo (0 : ℝ) 1) (μ.map Y) :=
      hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [IntegrableOn, hlaw, integrable_withDensity_iff_integrable_smul' hρ.ennreal_ofReal ht] at hi
    exact hi.congr he
  · rw [← integral_congr_ae he, ← integral_withDensity_eq_integral_toReal_smul
      hρ.ennreal_ofReal ht, ← hlaw, setIntegral_map measurableSet_Ioo
        hf.aestronglyMeasurable hY.aemeasurable]
    simp_rw [← indicator_comp_right Y]
    rw [integral_indicator (hY measurableSet_Ioo)]
    rfl

/-! ## Generation units and normalization -/

/-- For `N > 0`, all real `s, h, x` and any test function `f : ℝ → ℝ`, multiplying the
per-generation generator applied to `f` at `x` by `2N` gives the sweep generator with
scaled selection coefficient `2Ns`. The per-generation mean change and variance are
`s x (1-x) (h + (1-2h)x)` and `x (1-x)/(2N)`, respectively. -/
theorem generator_in_generations {N : ℝ} (hN : 0 < N) (s h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    2 * N * diffusionGenerator (fun y => s * y * (1 - y) * (h + (1 - 2 * h) * y))
      (fun y => y * (1 - y) / (2 * N)) f x =
      diffusionGenerator (sweepDrift (2 * (N * s)) h) (fun y => y * (1 - y)) f x := by
  unfold diffusionGenerator sweepDrift
  field_simp

/-- Frequency at generation `t ≥ 0` for a path `X` whose time unit is `2N` generations,
where `N > 0` is the effective population size. Negative times are clamped to zero. -/
def frequency (N : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  X ((2 * N)⁻¹ * t).toNNReal

/-- The scale ratio for initial frequency `p`, effective size `N`, selection `s` and
heterozygote coefficient `h`. For `N > 0` and `0 ≤ p ≤ 1` this is the probability of
fixation in `loadLaw`. -/
def chance (N s h p : ℝ) : ℝ :=
  fixationProb (dominanceDrift (N * s) h) (fun x => x * (1 - x)) p

/-- The fixation probability is positive at every positive starting frequency up to one. -/
theorem chance_pos (N s h : ℝ) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) : 0 < chance N s h p := by
  have reg := isRegularDiffusion_dominance (N * s) h
  have lt := reg.strictMonoOn_scaleFunction (left_mem_Icc.mpr zero_le_one)
    (Ioc_subset_Icc_self hp) hp.1
  rw [scaleFunction_zero] at lt
  exact div_pos lt reg.scaleFunction_one_pos

/-- The expected total substitutional load from `p`, integrating the one-locus deficit
against the interior density `φ p x t` at positive generation times. Boundary atoms do
not contribute. The integrals default to zero when not integrable. -/
def total (s h : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), ∫ x in Ioo (0 : ℝ) 1, substitutionalLoad s h x * φ p x t

/-- Load per substitution from `0 < p ≤ 1`: divide the total over all paths by the
fixation probability. This is not the mean load conditioned on fixation. -/
def perFixation (N s h : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) (p : Ioc (0 : ℝ) 1) : ℝ :=
  total s h φ p / chance N s h p

variable {N s p : ℝ} {τ : Ω → ℝ≥0∞} {φ : ℝ → ℝ → ℝ → ℝ}

/-- Almost surely, at every generation time `t ≥ 0` the path is in `(0,1)` exactly when
`t < τ`, and from `τ` onward it stays at its value at `τ`. For paths taking values in
`[0,1]`, this makes `τ` the first time the path reaches either endpoint. The definition
allows `τ = ∞`. -/
def AbsorbedAt (N : ℝ) (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0∞) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 ≤ t →
    (ENNReal.ofReal t < τ ω ↔ frequency N X t ω ∈ Ioo (0 : ℝ) 1) ∧
    (τ ω ≤ ENNReal.ofReal t → frequency N X t ω = frequency N X (τ ω).toReal ω)

/-- For each generation time `t > 0`, the slice `x ↦ φ p x t` is measurable on `ℝ` and
nonnegative on `(0,1)`. The pushforward of `μ` by `frequency N X t`, restricted to
`(0,1)`, has this density with respect to Lebesgue measure there. This excludes endpoint
atoms without normalizing by the probability of survival. -/
def InteriorDensity (N p : ℝ) (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (φ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Measurable (fun x => φ p x t) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ p x t) ∧
    (μ.map (frequency N X t)).restrict (Ioo (0 : ℝ) 1) =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (φ p x t))

private theorem finite_time (hN : 0 < N) (hX : IsWrightFisherDriftSolution
    (sweepDrift α h) ℱ μ X) (hτ : AbsorbedAt N μ X τ) : ∀ᵐ ω ∂μ, τ ω ≠ ∞ := by
  have hi := occupation hX (f := fun _ => (1 : ℝ)) continuous_const
    (show 0 < (2 * N)⁻¹ by positivity)
  filter_upwards [hi.prod_right_ae, hτ] with ω hw hstop
  intro hinf
  have hc : IntegrableOn (fun _ => (1 : ℝ)) (Ioi (0 : ℝ)) := by
    refine hw.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact indicator_of_mem ((hstop t (le_of_lt ht)).1.mp (hinf ▸ ENNReal.ofReal_lt_top)) _
  simp [integrableOn_const_iff, Real.volume_Ioi] at hc

open WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted in
private theorem fixation (hN : 0 < N)
    (hX : IsWrightFisherDriftSolution (sweepDrift (2 * (N * s)) h) ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hτ : AbsorbedAt N μ X τ) :
    μ.real {ω | frequency N X (τ ω).toReal ω = 1} = chance N s h p := by
  have hu := measureReal_fixation_sweepDrift (2 * (N * s)) h p Ω ℱ μ X hX h0
  rw [sweepDrift_eq_dominanceDrift, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hu
  refine (measureReal_congr ?_).trans hu
  filter_upwards [finite_time hN hX hτ, hτ] with ω hf ha
  have hs (t : ℝ≥0) (ht : ((2 * N)⁻¹ * (τ ω).toReal).toNNReal ≤ t) :
      X t ω = frequency N X (τ ω).toReal ω := by
    have hlt : (τ ω).toReal ≤ 2 * N * (t : ℝ) := by
      rw [← inv_mul_le_iff₀ (by positivity : 0 < 2 * N)]
      exact (Real.toNNReal_le_iff_le_coe).mp ht
    have hle : τ ω ≤ ENNReal.ofReal (2 * N * (t : ℝ)) := by
      simpa only [ENNReal.ofReal_toReal hf] using ENNReal.ofReal_le_ofReal hlt
    have he := (ha _ (by positivity) |>.2) hle
    simpa only [frequency, inv_mul_cancel_left₀ (by positivity : 2 * N ≠ 0),
      Real.toNNReal_coe] using he
  constructor
  · exact fun h1 => ⟨_, fun t ht => (hs t ht).trans h1⟩
  · rintro ⟨t, ht⟩
    exact (hs (max t _) (le_max_right _ _)).symm.trans (ht _ (le_max_left _ _))

omit [IsProbabilityMeasure μ] in
private theorem stopped (hτ : AbsorbedAt N μ X τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ∞)
    (f : ℝ → ℝ) :
    (fun ω => ∫ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator f (frequency N X t ω)) =ᵐ[μ]
      fun ω => ∫ t in Ioo (0 : ℝ) (τ ω).toReal, f (frequency N X t ω) := by
  filter_upwards [hτ, hf] with ω ha hfin
  have he : (fun t => (Ioo (0 : ℝ) 1).indicator f (frequency N X t ω)) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))]
      (Ioo (0 : ℝ) (τ ω).toReal).indicator (fun t => f (frequency N X t ω)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hx : frequency N X t ω ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) (τ ω).toReal := by
      rw [← (ha t (le_of_lt ht)).1, mem_Ioo, and_iff_right (show 0 < t from ht)]
      exact ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hfin
    simp only [indicator, hx]
  rw [integral_congr_ae he, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]

/-- **Expected total substitutional load and load for one gene substitution.** Let `N > 0`
be the effective size, `s, h` real selection and dominance coefficients, and `p ∈ [0,1]`.
On a filtered probability space let `X` be a continuous adapted `[0,1]`-valued process
with `X 0 = p` almost surely. In units of `2N` generations it solves the Wright–Fisher
martingale problem with sweep drift of strength `2Ns` for every `C²` test function.
In generations the mean change is `s x (1-x) (h+(1-2h)x)` and the variance is
`x (1-x)/(2N)` per unit time, as in `generator_in_generations`. Suppose `AbsorbedAt`
holds for `τ` in generations and `InteriorDensity` holds for `φ` at positive times.
Neither a finite mean for `τ` nor joint measurability of `φ` is assumed.

Absorption is almost surely finite. At each positive time the one-locus load times the
interior density is integrable over `(0,1)`. Its spatial integral is integrable over
positive times. The path integral of the load up to absorption is integrable under `μ`,
and its expectation equals the time integral of the spatial integral.
The fixation probability is the scale ratio with `S = Ns`, positive for `p > 0`. For
these starts the load per substitution divides the total, including the load on paths
that end in loss, by the fixation probability. Both endpoint starts have zero total, and
the load per substitution at one is zero.

Sources:
* M. Kimura and T. Maruyama, The substitutional load in a finite population, *Heredity*
  24 (1969), 101–114, <https://doi.org/10.1038/hdy.1969.10>, §3, definitions before
  (3.1) and after (3.3), (3.6), (3.9) and (3.10), pp. 106–107; for the haploid case
  §2, (2.4) and (2.5), pp. 102–103 (not read; unverified).
* T. Maruyama, An application of Kimura's formulae to define the evolutionary load in a
  small population, *Annual Report of the National Institute of Genetics, Japan* 17
  (1967), 72–73 (not read; unverified).
* M. Kimura and J. F. Crow, Natural selection and gene substitution, *Genet. Res.* 13
  (1969), 127–141, <https://doi.org/10.1017/S0016672300002846>, §5, p. 137
  (not read; unverified). -/
theorem loadLaw (hN : 0 < N) (hp : p ∈ Icc (0 : ℝ) 1)
    (hX : IsWrightFisherDriftSolution (sweepDrift (2 * (N * s)) h) ℱ μ X)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = p) (hτ : AbsorbedAt N μ X τ) (hφ : InteriorDensity N p μ X φ) :
    (∀ᵐ ω ∂μ, τ ω ≠ ∞) ∧
    (∀ t : ℝ, 0 < t → IntegrableOn (fun x => substitutionalLoad s h x * φ p x t) (Ioo 0 1)) ∧
    IntegrableOn (fun t => ∫ x in Ioo (0 : ℝ) 1, substitutionalLoad s h x * φ p x t) (Ioi 0) ∧
    Integrable (fun ω => ∫ t in Ioo (0 : ℝ) (τ ω).toReal,
      substitutionalLoad s h (frequency N X t ω)) μ ∧
    total s h φ p = (∫ ω, ∫ t in Ioo (0 : ℝ) (τ ω).toReal,
      substitutionalLoad s h (frequency N X t ω) ∂volume ∂μ) ∧
    μ.real {ω | frequency N X (τ ω).toReal ω = 1} = chance N s h p ∧
    chance N s h p =
      (∫ x in (0 : ℝ)..p, exp (-2 * (N * s) * (2 * h * x + (1 - 2 * h) * x ^ 2))) /
      (∫ x in (0 : ℝ)..1, exp (-2 * (N * s) * (2 * h * x + (1 - 2 * h) * x ^ 2))) ∧
    (∀ hpos : 0 < p, 0 < chance N s h p ∧
      perFixation N s h φ ⟨p, hpos, hp.2⟩ = total s h φ p / chance N s h p) ∧
    (p = 0 ∨ p = 1 → total s h φ p = 0) ∧
    (p = 1 → perFixation N s h φ ⟨1, by simp⟩ = 0) := by
  have hfin := finite_time hN hX hτ
  have hc : Continuous (substitutionalLoad s h) := by unfold substitutionalLoad; fun_prop
  have hm (t : ℝ) (ht : 0 < t) := marginal (Y := frequency N X t) (path_measurable hX _)
    hc (hφ t ht).1 (hφ t ht).2.1 (hφ t ht).2.2
  let F (ω : Ω) (t : ℝ) := (Ioo (0 : ℝ) 1).indicator (substitutionalLoad s h) (frequency N X t ω)
  have hi : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    occupation hX hc (show 0 < (2 * N)⁻¹ by positivity)
  have he : (fun t => ∫ ω, F ω t ∂μ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t => ∫ x in Ioo (0 : ℝ) 1, substitutionalLoad s h x * φ p x t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hm t ht).2.symm
  have hs := stopped hτ hfin (substitutionalLoad s h)
  have ht : total s h φ p = ∫ ω, ∫ t in Ioo (0 : ℝ) (τ ω).toReal,
      substitutionalLoad s h (frequency N X t ω) ∂volume ∂μ :=
    (integral_congr_ae he).symm.trans
      ((integral_integral_swap (f := F) hi).symm.trans (integral_congr_ae hs))
  have hend (ha : p = 0 ∨ p = 1) : total s h φ p = 0 := by
    rw [ht]
    apply integral_eq_zero_of_ae
    filter_upwards [hτ, h0] with ω hw hw0
    have hzero : τ ω = 0 := by
      by_contra! hne
      have hmem := (hw 0 le_rfl).1.mp (by simpa using pos_of_ne_zero hne)
      rcases ha with rfl | rfl <;> simp [frequency, hw0] at hmem
    simp [hzero]
  refine ⟨hfin, fun t h => (hm t h).1, hi.integral_prod_right.congr he,
    hi.integral_prod_left.congr hs, ht, fixation hN hX h0 hτ, ?_,
    fun hpos => ⟨chance_pos N s h ⟨hpos, hp.2⟩, rfl⟩, hend, ?_⟩
  · have heq (x : ℝ) : -2 * (N * s) * (2 * h - 1) * x * (1 - x) - 2 * (N * s) * x =
        -2 * (N * s) * (2 * h * x + (1 - 2 * h) * x ^ 2) := by ring
    simpa only [chance, heq] using fixationProb_dominance (N * s) h hp
  · rintro rfl
    exact div_eq_zero_iff.mpr (Or.inl (hend (Or.inr rfl)))

end TotalLoad
