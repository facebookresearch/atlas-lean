/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
public import Mathlib.Probability.Moments.Variance
import Domains.Biology.PopulationGenetics.Diffusion.SpeedDensity
import MathlibExt.Probability.Process.ContinuousOptionalStopping
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixation time moments of the conditioned sweep

`fixationTime_moments` identifies the first two moments for the entrance start at zero.
-/

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal ENNReal
open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (diffusionGenerator
  diffusionGenerator_eq_one_div_speedDensity speedDensity)

namespace Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMoments

noncomputable section

variable (α h : ℝ)

-- Write S for the scale, D for its density, G for the conditioned kernel, and I for [0,1].
local notation "S" => sweepScale α h
local notation "D" => sweepScaleDensity α h
local notation "G" => sweepGreen α h
local notation "I" => Icc (0 : ℝ) 1

/-! ### Scale coordinates -/

private theorem smooth_scale : ContDiff ℝ 2 S ∧ deriv S = D := by
  have hd : ∀ x, HasDerivAt S (D x) x := fun x =>
    ((continuous_sweepScaleDensity α h).integral_hasStrictDerivAt 0 x).hasDerivAt
  have he : deriv S = D := funext fun x => (hd x).deriv
  refine ⟨(contDiff_succ_iff_deriv (n := 1)).2 ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩,
    he⟩
  rw [he]
  unfold sweepScaleDensity
  fun_prop

private theorem scale_strict : StrictMono S := by
  apply strictMono_of_deriv_pos
  rw [(smooth_scale α h).2]
  exact fun _ => exp_pos _

private theorem continuous_secant (a : ℝ) : Continuous (dslope S a) := by
  have hs := (smooth_scale α h).1
  exact continuousOn_univ.mp ((continuousOn_dslope univ_mem).2
    ⟨hs.continuous.continuousOn, hs.differentiable (by decide) a⟩)

private theorem secant_zero {x : ℝ} (hx : 0 < x) : dslope S 0 x = S x / x := by
  rw [dslope_of_ne _ hx.ne', slope_def_field, show S 0 = 0 from intervalIntegral.integral_same,
    sub_zero, sub_zero]

-- The factor multiplying the polynomial in the scale coordinate in the generator's range.
private def weight (x : ℝ) := (1 - x) * D x ^ 2 / dslope S 0 x

local notation "W" => weight α h

private theorem weight_zero : W 0 = 1 := by
  rw [weight, dslope_same, (smooth_scale α h).2]
  simp [sweepScaleDensity]

private theorem continuous_weight : ContinuousOn W I := by
  have hD := continuous_sweepScaleDensity α h
  refine ContinuousOn.div (by fun_prop) (continuous_secant α h 0).continuousOn ?_
  intro x hx
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, dslope_same, (smooth_scale α h).2]
    exact (exp_pos _).ne'
  rw [secant_zero α h h0]
  exact (div_pos (sweepScale_pos α h h0) h0).ne'

private theorem weight_pos {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 < W x := by
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, weight_zero]; exact one_pos
  rw [weight, secant_zero α h h0]
  exact div_pos (mul_pos (sub_pos.mpr hx.2) (pow_pos (exp_pos _) _))
    (div_pos (sweepScale_pos α h h0) h0)

private theorem weight_mem (hα : 0 < α) (hh : h ∈ I) {x : ℝ} (hx : x ∈ I) : W x ∈ I := by
  rcases hx.2.eq_or_lt with rfl | h1
  · simp [weight]
  refine ⟨(weight_pos α h ⟨hx.1, h1⟩).le, ?_⟩
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, weight_zero]
  have hdec : ∀ y ∈ Icc 0 x, D x ≤ D y := by
    intro y hy
    apply exp_le_exp.mpr
    have hk : 0 ≤ h * (2 - x - y) + (1 - h) * (x + y) :=
      add_nonneg (mul_nonneg hh.1 (by linarith [hy.2]))
        (mul_nonneg (sub_nonneg.mpr hh.2) (add_nonneg hx.1 hy.1))
    linarith only [mul_nonneg (mul_nonneg hα.le (sub_nonneg.mpr hy.2)) hk]
  have hdx : D x ≤ 1 := by simpa [sweepScaleDensity] using hdec 0 ⟨le_rfl, h0.le⟩
  have hpos : 0 < D x := exp_pos _
  have hlow : D x ≤ S x / x := by
    have hi := intervalIntegral.integral_mono_on h0.le intervalIntegrable_const
      ((continuous_sweepScaleDensity α h).intervalIntegrable (μ := volume) 0 x) hdec
    rw [le_div_iff₀ h0, mul_comm]
    simpa [sweepScale] using hi
  rw [weight, secant_zero α h h0, div_le_one (hpos.trans_le hlow)]
  exact le_trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith))
    ((sq_le hpos.le hdx).trans hlow)

/-! ### The Green operator -/

private def potential (g : ℝ → ℝ) (x : ℝ) := ∫ y in (0 : ℝ)..1, G x y * g y

local notation "P" => potential α h

private theorem green_max {x y : ℝ} (hy : 0 < y) :
    G x y = 2 * (S 1 - S (max x y)) * S y ^ 2 /
      (S 1 * (y * (1 - y)) * D y * S (max x y)) := by
  unfold sweepGreen
  split_ifs with hxy
  · rw [max_eq_right hxy, pow_two, ← mul_assoc _ (S y) (S y),
      mul_div_mul_right _ _ (sweepScale_pos α h hy).ne']
  · rw [max_eq_left (le_of_not_ge hxy)]

private theorem green_le {x y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    G x y ≤ G 0 y := by
  by_cases hxy : x ≤ y
  · simp [sweepGreen, hxy, hy.1.le]
  have hx0 := hy.1.trans (lt_of_not_ge hxy)
  have hsx := sweepScale_pos α h hx0
  have hsy := sweepScale_pos α h hy.1
  have hs1 := sweepScale_pos α h one_pos
  have hd : 0 < D y := exp_pos _
  rw [sweepGreen, ite_eq_right hxy, sweepGreen, ite_eq_left hy.1.le]
  have hy0 := hy.1
  have hy1 := sub_pos.mpr hy.2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (sweepScale_mono α h (le_of_not_ge hxy)) hs1.le]

private theorem continuous_green_right (x : ℝ) : ContinuousOn (G x) (Ioo 0 1) := by
  have hs := (smooth_scale α h).1.continuous
  have hd := continuous_sweepScaleDensity α h
  refine ContinuousOn.congr (f := fun y => 2 * (S 1 - S (max x y)) * S y ^ 2 /
    (S 1 * (y * (1 - y)) * D y * S (max x y))) ?_ (fun y hy => green_max α h hy.1)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
  exact (mul_pos (mul_pos (mul_pos (sweepScale_pos α h one_pos)
    (mul_pos hy.1 (sub_pos.mpr hy.2))) (exp_pos _))
      (sweepScale_pos α h (lt_max_of_lt_right hy.1))).ne'

private theorem continuous_green_left {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Continuous fun x => G x y := by
  have hs := (smooth_scale α h).1.continuous
  simp_rw [green_max α h hy.1]
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  exact (mul_pos (mul_pos (mul_pos (sweepScale_pos α h one_pos)
    (mul_pos hy.1 (sub_pos.mpr hy.2))) (exp_pos _))
      (sweepScale_pos α h (lt_max_of_lt_right hy.1))).ne'

private def entrance (y : ℝ) := 2 * dslope S 1 y * dslope S 0 y / (S 1 * D y)

private theorem continuous_entrance : Continuous (entrance α h) := by
  have h0 := continuous_secant α h 0
  have h1 := continuous_secant α h 1
  have hd := continuous_sweepScaleDensity α h
  unfold entrance
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ =>
    (mul_pos (sweepScale_pos α h one_pos) (exp_pos _)).ne'

private theorem entrance_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : G 0 y = entrance α h y := by
  rw [sweepGreen, ite_eq_left hy.1.le, entrance, secant_zero α h hy.1, dslope_of_ne _ hy.2.ne,
    slope_def_field, ← neg_sub 1 y, ← neg_sub (S 1) (S y), neg_div_neg_eq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem green_bound : ∃ B : ℝ, ∀ x ∈ I, ∀ y ∈ Ioo (0 : ℝ) 1, ‖G x y‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_entrance α h).continuousOn (s := I))
  refine ⟨B, fun x hx y hy => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sweepGreen_nonneg α h hx (Ioo_subset_Icc_self hy))]
  refine (green_le α h hy).trans ?_
  rw [entrance_eq α h hy]
  exact (le_abs_self _).trans (hB _ (Ioo_subset_Icc_self hy))

private theorem green_mul_integrable {g : ℝ → ℝ} (hg : ContinuousOn g I) {x : ℝ} (hx : x ∈ I) :
    IntegrableOn (fun y => G x y * g y) (Ioo 0 1) := by
  obtain ⟨B, hB⟩ := green_bound α h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine Integrable.of_bound (((continuous_green_right α h x).mul
    (hg.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo) (B * C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [norm_mul]
  exact mul_le_mul (hB x hx y hy) (hC y (Ioo_subset_Icc_self hy)) (norm_nonneg _)
    ((norm_nonneg _).trans (hB x hx y hy))

private theorem green_interval {g : ℝ → ℝ} (hg : ContinuousOn g I) {x a b : ℝ} (hx : x ∈ I)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun y => G x y * g y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact (green_mul_integrable α h hg hx).mono_set (Ioo_subset_Ioo ha hb)

private theorem potential_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → ℝ} {x : ℝ} (hu : ∀ᶠ i in l, u i ∈ I) (hux : Tendsto u l (𝓝 x))
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ i, ContinuousOn (f i) I)
    {C : ℝ} (hC : ∀ i, ∀ y ∈ I, ‖f i y‖ ≤ C)
    (hlim : ∀ y ∈ Ioo (0 : ℝ) 1, Tendsto (fun i => f i y) l (𝓝 (g y))) :
    Tendsto (fun i => P (f i) (u i)) l (𝓝 (P g x)) := by
  obtain ⟨B, hB⟩ := green_bound α h
  simp only [potential, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B * C) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [hu] with i hi using (green_mul_integrable α h (hf i) hi).1
  · filter_upwards [hu] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [norm_mul]
    exact mul_le_mul (hB _ hi y hy) (hC i y (Ioo_subset_Icc_self hy)) (norm_nonneg _)
      ((norm_nonneg _).trans (hB _ hi y hy))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (((continuous_green_left α h hy).tendsto x).comp hux).mul (hlim y hy)

private theorem continuous_potential {g : ℝ → ℝ} (hg : ContinuousOn g I) :
    ContinuousOn (P g) I := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  intro x _
  exact potential_limit α h (u := id) self_mem_nhdsWithin nhdsWithin_le_nhds
    (f := fun _ => g) (fun _ => hg) (fun _ => hC) (fun _ _ => tendsto_const_nhds)

private theorem potential_one {g : ℝ → ℝ} : P g 1 = 0 := by
  unfold potential
  trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
  · refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun y hy => ?_
    simp [sweepGreen, not_le.mpr hy.2]
  exact intervalIntegral.integral_zero

private theorem potential_bound {g : ℝ → ℝ} {C : ℝ} (hC : ∀ y ∈ I, ‖g y‖ ≤ C)
    {x : ℝ} (hx : x ∈ I) : ‖P g x‖ ≤ sweepMeanTime α h * C := by
  have hi : IntegrableOn (G 0) (Ioo (0 : ℝ) 1) := by
    simpa using green_mul_integrable α h (g := fun _ => 1) continuousOn_const
      (x := 0) ⟨le_rfl, zero_le_one⟩
  simp only [potential, sweepMeanTime, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (hi.mul_const _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hy' := Ioo_subset_Icc_self hy
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sweepGreen_nonneg α h hx hy')]
  exact mul_le_mul (green_le α h hy) (hC _ hy') (norm_nonneg _)
    (sweepGreen_nonneg α h ⟨le_rfl, zero_le_one⟩ hy')

/-! ### Polynomial tests in the scale coordinate -/

-- Every polynomial is of the form F' + z F''/2. This avoids singular test functions at zero.
private theorem polynomial_test (p : Polynomial ℝ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧
      ∀ z, p.eval z = deriv F z + z / 2 * deriv (deriv F) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, hf, he⟩ := hp
    obtain ⟨g, hg, hg'⟩ := hq
    have hdf := hf.differentiable (by decide)
    have hdg := hg.differentiable (by decide)
    have hd : deriv (f + g) = deriv f + deriv g :=
      funext fun z => deriv_add (hdf z) (hdg z)
    refine ⟨f + g, hf.add hg, fun z => ?_⟩
    rw [Polynomial.eval_add, he, hg', hd, deriv_add
      ((hf.deriv' (n := 1)).differentiable (by decide) z)
      ((hg.deriv' (n := 1)).differentiable (by decide) z), Pi.add_apply]
    ring
  | monomial n a =>
    let c := 2 * a / (n + 2 : ℝ)
    let f := fun z : ℝ => c / (n + 1 : ℝ) * z ^ (n + 1)
    have hd : deriv f = fun z => c * z ^ n := by
      funext z
      rw [((hasDerivAt_pow (n + 1) z).const_mul (c / (n + 1 : ℝ))).deriv]
      push_cast
      field_simp
    refine ⟨f, by unfold f; fun_prop, fun z => ?_⟩
    rw [Polynomial.eval_monomial, hd, ((hasDerivAt_pow n z).const_mul c).deriv]
    dsimp [c]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      field_simp
      ring

private def rate (p : Polynomial ℝ) (x : ℝ) := W x * p.eval (S x)

private theorem continuous_rate (p : Polynomial ℝ) : ContinuousOn (rate α h p) I :=
  (continuous_weight α h).mul (p.continuous.comp (smooth_scale α h).1.continuous).continuousOn

private theorem generator_test {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {p : Polynomial ℝ}
    (hp : ∀ z, p.eval z = deriv F z + z / 2 * deriv (deriv F) z) {x : ℝ} (hx : x ∈ I) :
    diffusionGenerator (conditionedSweepDrift α h) (fun y => y * (1 - y)) (F ∘ S) x =
      rate α h p x := by
  have hs := (smooth_scale α h).1
  have hd (z : ℝ) : deriv (F ∘ S) z = deriv F (S z) * D z := by
    rw [deriv_comp z (hF.differentiable (by decide) _) (hs.differentiable (by decide) _),
      (smooth_scale α h).2]
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, diffusionGenerator, hd, rate, weight_zero, hp]
    simp [conditionedSweepDrift, sweepScale, sweepScaleDensity]
  rcases hx.2.eq_or_lt with h1 | h1
  · rw [h1, diffusionGenerator, (tendsto_conditionedSweepDrift_zero α h).2]
    simp [rate, weight]
  have hi : x ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
  have he := diffusionGenerator_eq_one_div_speedDensity (isRegularDiffusion_sweepDrift α h)
    (f := F ∘ S) (((hF.comp hs).deriv' (n := 1)).differentiable (by decide)).differentiableOn hi
  have hq : (fun y => deriv (F ∘ S) y /
      MathlibExt.Biology.PopulationGenetics.Diffusion.scaleDensity (sweepDrift α h)
        (fun z => z * (1 - z)) y) =ᶠ[𝓝 x] deriv F ∘ S := by
    filter_upwards [Icc_mem_nhds h0 h1] with y hy
    rw [hd, scaleDensity_sweepDrift α h hy, mul_div_cancel_right₀ _ (show D y ≠ 0 from
      (exp_pos _).ne')]
    rfl
  rw [hq.deriv_eq, deriv_comp x ((hF.deriv' (n := 1)).differentiable (by decide) _)
    (hs.differentiable (by decide) _), (smooth_scale α h).2, speedDensity,
    scaleDensity_sweepDrift α h hx, diffusionGenerator] at he
  rw [diffusionGenerator, conditionedSweepDrift, ite_eq_right h0.ne', add_mul, ← add_assoc,
    he, hd, rate, weight, secant_zero α h h0, hp]
  have hS := sweepScale_pos α h h0
  have hD : 0 < D x := exp_pos _
  have h1' := sub_pos.mpr h1
  field_simp
  ring

-- The two branches of G have different primitives. Their boundary terms at x cancel
-- except for F(S(x)); the factor S(y)^2 at the lower end also covers the start x = 0.
private theorem potential_test {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {p : Polynomial ℝ}
    (hp : ∀ z, p.eval z = deriv F z + z / 2 * deriv (deriv F) z) {x : ℝ} (hx : x ∈ I) :
    P (rate α h p) x = F (S 1) - F (S x) := by
  have hs := (smooth_scale α h).1.continuous
  have hj := hF.continuous_deriv (by decide)
  have hds (z : ℝ) : HasDerivAt S (D z) z := by
    rw [← (smooth_scale α h).2]
    exact ((smooth_scale α h).1.differentiable (by decide) z).hasDerivAt
  have hdj (z : ℝ) := (((hF.deriv' (n := 1)).differentiable (by decide)
    (S z)).hasDerivAt.comp z (hds z))
  let A := fun y => (S 1 - S x) / (S 1 * S x) * S y ^ 2 * deriv F (S y)
  let B := fun y => F (S y) + (S 1 - S y) / S 1 * S y * deriv F (S y)
  have hl := green_interval α h (continuous_rate α h p) hx le_rfl hx.1 hx.2
  have hr := green_interval α h (continuous_rate α h p) hx hx.1 hx.2 le_rfl
  have hS1 := sweepScale_pos α h one_pos
  have hleft : ∫ y in (0 : ℝ)..x, G x y * rate α h p y = A x - A 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (show Continuous A by unfold A; fun_prop).continuousOn (fun y hy => ?_) hl
    have hSx := sweepScale_pos α h (hy.1.trans hy.2)
    have hSy := sweepScale_pos α h hy.1
    have hD : 0 < D y := exp_pos _
    have hy0 := hy.1
    have hy1 := sub_pos.mpr (hy.2.trans_le hx.2)
    refine HasDerivAt.congr_deriv (f := A)
      ((((hds y).fun_pow 2).const_mul ((S 1 - S x) / (S 1 * S x))).fun_mul (hdj y)) ?_
    rw [sweepGreen, ite_eq_right (not_le.mpr hy.2), rate, hp, weight, secant_zero α h hy.1]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  have hright : ∫ y in x..1, G x y * rate α h p y = B 1 - B x := by
    have hf := hF.continuous
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      (show Continuous B by unfold B; fun_prop).continuousOn (fun y hy => ?_) hr
    have hy0 := hx.1.trans_lt hy.1
    have hSy := sweepScale_pos α h hy0
    have hD : 0 < D y := exp_pos _
    have hy1 := sub_pos.mpr hy.2
    refine HasDerivAt.congr_deriv (f := B)
      ((((hF.differentiable (by decide) _).hasDerivAt.comp y (hds y))).fun_add
        (((((hds y).const_sub (S 1)).div_const (S 1)).fun_mul (hds y)).fun_mul (hdj y))) ?_
    rw [sweepGreen, ite_eq_left hy.1.le, rate, hp, weight, secant_zero α h hy0]
    field_simp
    ring
  rw [potential, ← intervalIntegral.integral_add_adjacent_intervals hl hr, hleft, hright]
  have hx' : A x + F (S x) = B x := by
    dsimp [A, B]
    rcases hx.1.eq_or_lt with h0 | h0
    · simp [← h0, sweepScale]
    have hSx := sweepScale_pos α h h0
    field_simp
    ring
  have ha : A 0 = 0 := by simp [A, sweepScale]
  have hb : B 1 = F (S 1) := by simp [B]
  linarith only [ha, hb, hx']

-- Approximate g/(W + ε) in scale coordinates, then multiply by W. Only convergence
-- below one is needed, since the path integrals are stopped at the first visit to one.
private theorem approx_rate (hα : 0 < α) (hh : h ∈ I) {g : ℝ → ℝ} (hg : ContinuousOn g I) :
    ∃ (p : ℕ → Polynomial ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n, ∀ x ∈ I, ‖rate α h (p n) x‖ ≤ C) ∧
      ∀ x ∈ Ico (0 : ℝ) 1, Tendsto (fun n => rate α h (p n) x) atTop (𝓝 (g x)) := by
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (n : ℕ) (x : ℝ) := g x / (W x + ε n)
  have hf (n : ℕ) : ContinuousOn (f n) I := hg.div
    ((continuous_weight α h).add continuousOn_const) fun x hx =>
      (add_pos_of_nonneg_of_pos (weight_mem α h hα hh hx).1 (hε n)).ne'
  have hs := (smooth_scale α h).1.continuous
  have hm := scale_strict α h
  have hi := hm.isEmbedding_of_ordConnected (isPreconnected_range hs).ordConnected
  have he (n : ℕ) : ∃ p : Polynomial ℝ, ∀ x ∈ I, |p.eval (S x) - f n x| < ε n := by
    have hc : ContinuousOn (f n ∘ Function.invFun S) (S '' I) := by
      rw [hi.isInducing.continuousOn_image_iff]
      simpa [Function.comp_def, Function.leftInverse_invFun hm.injective _] using hf n
    have him := ContinuousOn.image_Icc_of_monotoneOn (f := S) (a := 0) (b := 1) zero_le_one
      hs.continuousOn (hm.monotone.monotoneOn _)
    rw [him] at hc
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn _ _ _ hc _ (hε n)
    refine ⟨p, fun x hx => ?_⟩
    simpa only [Function.comp_apply, Function.leftInverse_invFun hm.injective x] using
      hp (S x) ⟨hm.monotone hx.1, hm.monotone hx.2⟩
  choose p hp using he
  have herr (n : ℕ) (x : ℝ) (hx : x ∈ I) :
      ‖rate α h (p n) x - W x * f n x‖ ≤ ε n := by
    rw [rate, ← mul_sub, norm_mul, Real.norm_of_nonneg (weight_mem α h hα hh hx).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_mem α h hα hh hx).2).trans
      (hp n x hx).le
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨p, 1 + M, by linarith [(norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)], ?_, ?_⟩
  · intro n x hx
    have hw := (weight_mem α h hα hh hx).1
    have hr : ‖W x * f n x‖ ≤ M := by
      rw [show W x * f n x = W x / (W x + ε n) * g x by unfold f; ring,
        norm_mul, Real.norm_of_nonneg (div_nonneg hw (add_nonneg hw (hε n).le))]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one
        (add_pos_of_nonneg_of_pos hw (hε n))).2 (le_add_of_nonneg_right (hε n).le))).trans (hM x hx)
    have hε1 : ε n ≤ 1 := by
      rw [show ε n = 1 / (n + 1 : ℝ) from rfl, div_le_one (by positivity)]
      simp
    exact (norm_le_norm_sub_add _ _).trans (add_le_add ((herr n x hx).trans hε1) hr)
  · intro x hx
    have hw := weight_pos α h hx
    have ht : Tendsto (fun n => W x * f n x) atTop (𝓝 (g x)) := by
      have ht := (tendsto_const_nhds (x := W x)).mul
        ((tendsto_const_nhds (x := g x)).div ((tendsto_const_nhds (x := W x)).add hε0)
          (by simpa using hw.ne'))
      simpa only [f, Pi.div_apply, add_zero, mul_div_cancel₀ _ hw.ne'] using ht
    have hz : Tendsto (fun n => rate α h (p n) x - W x * f n x) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => herr n x (Ico_subset_Icc_self hx)) hε0
    simpa only [sub_add_cancel, zero_add] using hz.add ht

/-! ### Bounded first visits to one -/

open MathlibExt.Probability.ContinuousOptionalStoppingWanted.Martingale

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

-- Unlike `fixationTime`, this clock runs to t on paths with no visit.
open Classical in
private def clock (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if ∃ s, X s ω = 1 then min t (fixationTime X ω) else t

private theorem clock_le (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : clock X t ω ≤ t := by
  unfold clock
  split
  · exact min_le_left _ _
  · exact le_rfl

private theorem clock_hit (hc : ∀ ω, Continuous fun t => X t ω) {ω : Ω} (he : ∃ s, X s ω = 1) :
    X (fixationTime X ω) ω = 1 :=
  (isClosed_eq (hc ω) (continuous_const (y := (1 : ℝ)))).csInf_mem he (OrderBot.bddBelow _)

private theorem clock_before {t s : ℝ≥0} {ω : Ω} (hlt : s < clock X t ω) : X s ω ≠ 1 := by
  intro he
  rw [clock, ite_eq_left (show ∃ r, X r ω = 1 from ⟨s, he⟩)] at hlt
  exact (not_le_of_gt hlt) ((min_le_right _ _).trans (csInf_le' (s := {r | X r ω = 1}) he))

variable {α h}

private theorem clock_stopping (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (t : ℝ≥0) : IsStoppingTime ℱ (fun ω => (clock X t ω : WithTop ℝ≥0)) := by
  intro u
  by_cases htu : t ≤ u
  · simpa only [WithTop.coe_le_coe, show ∀ ω, clock X t ω ≤ u from fun ω =>
      (clock_le X t ω).trans htu, ofPred_true] using (MeasurableSet.univ (m := ℱ u))
  let Y (s : Icc (0 : ℝ≥0) u) (ω : Ω) := ENNReal.ofReal (X s ω)
  have hm : Measurable[ℱ u] (⨆ s, Y s) :=
    measurable_iSup_of_lowerSemicontinuous
      (fun s => ((hX.2.2.1 s).mono (ℱ.mono s.2.2)).measurable.ennreal_ofReal)
      (fun ω => (ENNReal.continuous_ofReal.comp
        ((hX.2.1 ω).comp continuous_subtype_val)).lowerSemicontinuous)
  have hset : {ω | (clock X t ω : WithTop ℝ≥0) ≤ ↑u} = {ω | (1 : ℝ≥0∞) ≤ (⨆ s, Y s) ω} := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, iSup_apply]
    constructor
    · intro hw
      have he : ∃ s, X s ω = 1 := by
        by_contra hn
        rw [clock, ite_eq_right hn] at hw
        exact htu hw
      rw [clock, ite_eq_left he, min_le_iff] at hw
      refine le_iSup_of_le (⟨fixationTime X ω, zero_le, hw.resolve_left htu⟩ : Icc (0 : ℝ≥0) u) ?_
      simp [Y, clock_hit hX.2.1 he]
    · intro hw
      obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ u from zero_le)) (hX.2.1 ω).continuousOn
      have hv : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (X s ω) :=
        hw.trans (iSup_le fun i => ENNReal.ofReal_le_ofReal (hmax i.2))
      have hs1 : X s ω = 1 := le_antisymm (hX.1 s ω).2
        ((ENNReal.ofReal_le_ofReal_iff (hX.1 s ω).1).mp (by simpa using hv))
      exact le_trans (le_of_not_gt fun hl => clock_before hl hs1) hs.2
  rw [hset]
  exact measurableSet_le measurable_const hm

private theorem clock_measurable
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (t : ℝ≥0) : Measurable (clock X t) := by
  simpa only [WithTop.untopA, WithTop.untopD_coe] using
    (clock_stopping hX t).measurable.untopA.mono (clock_stopping hX t).measurableSpace_le le_rfl

private theorem at_clock_measurable
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    {g : ℝ → ℝ} (hg : ContinuousOn g I) (t : ℝ≥0) : Measurable fun ω => g (X (clock X t ω) ω) := by
  have hm : Measurable fun ω => X (clock X t ω) ω := by
    exact (measurable_stoppedValue (hX.2.2.1.isStronglyProgressive_of_continuous hX.2.1)
        (clock_stopping hX t)).mono (clock_stopping hX t).measurableSpace_le le_rfl
  exact hg.domRestrict.measurable.comp (hm.subtype_mk (h := fun ω => hX.1 _ ω))

variable [IsProbabilityMeasure μ]

private theorem at_clock_integrable
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    {g : ℝ → ℝ} (hg : ContinuousOn g I) (t : ℝ≥0) :
    Integrable (fun ω => g (X (clock X t ω) ω)) μ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact Integrable.of_bound (at_clock_measurable hX hg t).aestronglyMeasurable B
    (ae_of_all _ fun ω => hB _ (hX.1 _ ω))

/-! ### Stopped occupation formula -/

private def occupation (X : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫ s in (0 : ℝ)..(clock X t ω : ℝ), g (X s.toNNReal ω)

private theorem clock_sampling (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ μ) (hMc : ∀ ω, Continuous fun u => M u ω)
    (t : ℝ≥0) : (fun ω => M (clock X t ω) ω) =ᵐ[μ]
      μ[M t | (clock_stopping hX t).measurableSpace] := by
  have hs := stoppedValue_ae_eq_condExp_of_le_of_continuous hM hMc (clock_stopping hX t)
    (isStoppingTime_const ℱ t) (fun ω => WithTop.coe_le_coe.mpr (clock_le X t ω))
    (n := t) (fun _ => le_rfl)
  rw [stoppedValue_const] at hs
  exact hs

private theorem stopped_test (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) (p : Polynomial ℝ) (t : ℝ≥0) :
    Integrable (occupation X (rate α h p) t) μ ∧
      ∫ ω, occupation X (rate α h p) t ω ∂μ =
        P (rate α h p) 0 - ∫ ω, P (rate α h p) (X (clock X t ω) ω) ∂μ := by
  obtain ⟨F, hF, hp⟩ := polynomial_test p
  let g := rate α h p
  have hg := continuous_rate α h p
  have hc := continuous_potential α h hg
  let M (u : ℝ≥0) (ω : Ω) := P g (X 0 ω) - P g (X u ω) -
    ∫ s in (0 : ℝ)..(u : ℝ), g (X s.toNNReal ω)
  have hM : Martingale M ℱ μ := by
    have he : M = fun u ω => (F ∘ S) (X u ω) - (F ∘ S) (X 0 ω) -
        ∫ s in (0 : ℝ)..(u : ℝ), diffusionGenerator (conditionedSweepDrift α h)
          (fun y => y * (1 - y)) (F ∘ S) (X s.toNNReal ω) := by
      funext u ω
      simp only [M, g, potential_test α h hF hp (hX.1 _ _),
        generator_test α h hF hp (hX.1 _ _), Function.comp_apply]
      ring
    rw [he]
    exact hX.2.2.2 _ (hF.comp (smooth_scale α h).1)
  have hMc (ω : Ω) : Continuous fun u => M u ω := by
    have hpath : Continuous fun s : ℝ => g (X s.toNNReal ω) :=
      hg.comp_continuous ((hX.2.1 ω).comp continuous_real_toNNReal) (fun _ => hX.1 _ _)
    exact (continuous_const.sub (hc.comp_continuous (hX.2.1 ω) (fun _ => hX.1 _ _))).sub
      ((intervalIntegral.continuous_primitive (μ := volume) (fun _ _ =>
        hpath.intervalIntegrable _ _) 0).comp NNReal.continuous_coe)
  have hr := clock_stopping hX t
  have hstop := clock_sampling hX hM hMc t
  have hzero : ∫ ω, M t ω ∂μ = 0 := by
    have he := hM.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
    simpa [M] using he.symm
  have he : occupation X g t =ᵐ[μ] fun ω =>
      (P g 0 - P g (X (clock X t ω) ω)) - μ[M t | hr.measurableSpace] ω := by
    filter_upwards [hX0, hstop] with ω h0 hs
    rw [← hs]
    simp only [M, h0, occupation]
    ring
  have hi := at_clock_integrable hX hc t
  have hi' : Integrable (fun ω => P g 0 - P g (X (clock X t ω) ω)) μ :=
    (integrable_const (P g 0)).sub hi
  refine ⟨(hi'.sub integrable_condExp).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hi' integrable_condExp,
    integral_condExp hr.measurableSpace_le, hzero, sub_zero, integral_sub (integrable_const _) hi]
  simp [g]

private theorem stopped_green (hα : 0 < α) (hh : h ∈ I)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) {g : ℝ → ℝ} (hg : ContinuousOn g I) (t : ℝ≥0) :
    ∫ ω, occupation X g t ω ∂μ = P g 0 - ∫ ω, P g (X (clock X t ω) ω) ∂μ := by
  obtain ⟨p, C, hC, hb, hlim⟩ := approx_rate α h hα hh hg
  let f (n : ℕ) := rate α h (p n)
  have hf n := continuous_rate α h (p n)
  have hv {x : ℝ} (hx : x ∈ I) : Tendsto (fun n => P (f n) x) atTop (𝓝 (P g x)) :=
    potential_limit α h (u := fun _ => x) (Eventually.of_forall fun _ => hx)
      tendsto_const_nhds hf hb (fun y hy => hlim y (Ioo_subset_Ico_self hy))
  have ht : Tendsto (fun n => ∫ ω, P (f n) (X (clock X t ω) ω) ∂μ) atTop
      (𝓝 (∫ ω, P g (X (clock X t ω) ω) ∂μ)) := by
    exact tendsto_integral_of_dominated_convergence (fun _ => sweepMeanTime α h * C)
      (fun n => (at_clock_integrable hX (continuous_potential α h (hf n)) t).1)
      (integrable_const _) (fun n => ae_of_all _ fun ω => potential_bound α h (hb n) (hX.1 _ _))
      (ae_of_all _ fun ω => hv (hX.1 _ _))
  have ho : Tendsto (fun n => ∫ ω, occupation X (f n) t ω ∂μ) atTop
      (𝓝 (∫ ω, occupation X g t ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C * (t : ℝ))
      (fun n => (stopped_test hX hX0 (p n) t).1.1) (integrable_const _) ?_ ?_
    · intro n
      refine ae_of_all _ fun ω => ?_
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ => hb n _ (hX.1 s.toNNReal ω))).trans ?_
      rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg (clock X t ω))]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (clock_le X t ω)) hC
    · refine ae_of_all _ fun ω => ?_
      simp only [occupation, intervalIntegral.integral_of_le (NNReal.coe_nonneg (clock X t ω)),
        integral_Ioc_eq_integral_Ioo]
      refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n =>
        ((hf n).comp_continuous ((hX.2.1 ω).comp continuous_real_toNNReal)
          (fun _ => hX.1 _ _)).aestronglyMeasurable) (integrable_const _)
          (fun n => ae_of_all _ fun s => hb n _ (hX.1 _ _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hlt : s.toNNReal < clock X t ω := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs.1.le]
        exact hs.2
      exact hlim _ ⟨(hX.1 _ _).1, lt_of_le_of_ne (hX.1 _ _).2 (clock_before hlt)⟩
  exact tendsto_nhds_unique ho (((hv (x := 0) ⟨le_rfl, zero_le_one⟩).sub ht).congr
    (fun n => (stopped_test hX hX0 (p n) t).2.symm))

/-! ### Two moment identities at a bounded time -/

-- U is the mean-time potential, V its potential. Stopping at the visit itself avoids
-- any assumption on the motion after fixation.
local notation "U" => P (fun _ => 1)
local notation "V" => P U

private theorem clock_power_integrable
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (t : ℝ≥0) (k : ℕ) : Integrable (fun ω => (clock X t ω : ℝ) ^ k) μ := by
  have hm := NNReal.continuous_coe.measurable.comp (clock_measurable hX t)
  refine Integrable.of_bound ((hm.pow_const k).aestronglyMeasurable) ((t : ℝ) ^ k) ?_
  refine ae_of_all _ fun ω => ?_
  simp only [Real.norm_of_nonneg (pow_nonneg (NNReal.coe_nonneg _) _)]
  exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr (clock_le X t ω)) _

private theorem clock_mean (hα : 0 < α) (hh : h ∈ I)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) (t : ℝ≥0) :
    ∫ ω, (clock X t ω : ℝ) ∂μ = U 0 - ∫ ω, U (X (clock X t ω) ω) ∂μ := by
  simpa [occupation] using stopped_green hα hh hX hX0 (g := fun _ => 1) continuousOn_const t

private def elapsedPlusRemaining (α h : ℝ) (X : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) :=
  (clock X s.toNNReal ω : ℝ) + potential α h (fun _ => 1) (X (clock X s.toNNReal ω) ω)

omit [IsProbabilityMeasure μ] in
private theorem continuous_elapsed
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) (ω : Ω) :
    Continuous fun s => elapsedPlusRemaining α h X s ω := by
  have hc : Continuous fun s : ℝ => clock X s.toNNReal ω := by
    by_cases he : ∃ u, X u ω = 1
    · simp only [clock, he, ↓reduceIte]
      exact continuous_real_toNNReal.min continuous_const
    · simpa [clock, he] using continuous_real_toNNReal
  exact (NNReal.continuous_coe.comp hc).add ((continuous_potential α h
    (g := fun _ => 1) continuousOn_const).comp_continuous ((hX.2.1 ω).comp hc) (fun _ => hX.1 _ _))

-- Before the visit the clock grows at unit speed; afterwards the remaining potential is zero.
omit [IsProbabilityMeasure μ] in
private theorem path_integral
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) (t : ℝ≥0) (ω : Ω) :
    occupation X U t ω = (∫ s in (0 : ℝ)..(t : ℝ), elapsedPlusRemaining α h X s ω) +
      (clock X t ω : ℝ) ^ 2 / 2 - (t : ℝ) * (clock X t ω : ℝ) := by
  let r := clock X t ω
  let f := fun s => elapsedPlusRemaining α h X s ω
  have hf := continuous_elapsed hX ω
  have hr : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr (clock_le X t ω)
  have hleft : ∫ s in (0 : ℝ)..(r : ℝ), f s = (r : ℝ) ^ 2 / 2 + occupation X U t ω := by
    have hc : Continuous fun s : ℝ => U (X s.toNNReal ω) :=
      (continuous_potential α h continuousOn_const).comp_continuous
        ((hX.2.1 ω).comp continuous_real_toNNReal) (fun _ => hX.1 _ _)
    trans ∫ s in (0 : ℝ)..(r : ℝ), s + U (X s.toNNReal ω)
    · refine intervalIntegral.integral_congr_Ioo_of_le (NNReal.coe_nonneg _) fun s hs => ?_
      have hsr : s.toNNReal ≤ r := NNReal.coe_le_coe.mp (by
        rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2.le)
      have he : clock X s.toNNReal ω = s.toNNReal := by
        unfold r clock at hsr
        unfold clock
        split_ifs at hsr ⊢ with he
        · exact min_eq_left (hsr.trans (min_le_right _ _))
        · rfl
      simp only [f, elapsedPlusRemaining, he, Real.coe_toNNReal _ hs.1.le]
    · rw [intervalIntegral.integral_add (f := fun s : ℝ => s) (continuous_id.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), integral_id]
      simp [occupation, r]
  have hright : ∫ s in (r : ℝ)..(t : ℝ), f s = ((t : ℝ) - r) * r := by
    trans ∫ _ in (r : ℝ)..(t : ℝ), (r : ℝ)
    · refine intervalIntegral.integral_congr_Ioo_of_le hr fun s hs => ?_
      have hrt : r < t := NNReal.coe_lt_coe.mp (hs.1.trans hs.2)
      have he : ∃ u, X u ω = 1 := by
        by_contra hn
        simp [r, clock, hn] at hrt
      have hrT : r = fixationTime X ω := by
        unfold r clock at hrt ⊢
        rw [ite_eq_left he, min_lt_iff] at hrt
        rw [ite_eq_left he, min_eq_right (hrt.resolve_left (lt_irrefl _)).le]
      have hsr : r ≤ s.toNNReal := NNReal.coe_le_coe.mp (hs.1.le.trans (Real.le_coe_toNNReal _))
      rw [hrT] at hsr
      simp only [f, elapsedPlusRemaining, clock, ite_eq_left he, min_eq_right hsr,
        clock_hit hX.2.1 he, potential_one, add_zero, hrT]
    · simp
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (0 : ℝ) r) (hf.intervalIntegrable r t)
  change (∫ s in (0 : ℝ)..(r : ℝ), f s) + (∫ s in (r : ℝ)..(t : ℝ), f s) = _ at he
  rw [hleft, hright] at he
  unfold r at he
  linarith only [he]

private theorem integrated_mean (hα : 0 < α) (hh : h ∈ I)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) (t : ℝ≥0) :
    Integrable (fun ω => ∫ s in (0 : ℝ)..(t : ℝ), elapsedPlusRemaining α h X s ω) μ ∧
      ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), elapsedPlusRemaining α h X s ω) ∂μ = (t : ℝ) * U 0 := by
  let f := elapsedPlusRemaining α h X
  have hu : ContinuousOn U I := continuous_potential α h continuousOn_const
  have hm : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable (continuous_elapsed hX) fun s =>
      (NNReal.continuous_coe.measurable.comp (clock_measurable hX s.toNNReal)).add
        (at_clock_measurable hX hu _)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable ((t : ℝ) + B) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with z hz
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB _ (hX.1 _ _)))
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    refine (NNReal.coe_le_coe.mpr (clock_le X z.1.toNNReal z.2)).trans ?_
    rw [Real.coe_toNNReal _ hz.1.le]
    exact hz.2
  have he (s : ℝ) : ∫ ω, f s ω ∂μ = U 0 := by
    have hc : Integrable (fun ω => (clock X s.toNNReal ω : ℝ)) μ := by
      simpa using clock_power_integrable hX s.toNNReal 1
    unfold f elapsedPlusRemaining
    rw [integral_add hc (at_clock_integrable hX hu _), clock_mean hα hh hX hX0, sub_add_cancel]
  simp only [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi]
  simp_rw [he]
  rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  simp

-- Integrating the first moment identity in time expresses the second moment in terms
-- of the occupation of U. The two boundary terms vanish when the clock stops.
private theorem clock_second (hα : 0 < α) (hh : h ∈ I)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) (t : ℝ≥0) :
    ∫ ω, (clock X t ω : ℝ) ^ 2 ∂μ = 2 * (V 0 - (∫ ω, V (X (clock X t ω) ω) ∂μ) -
      (t : ℝ) * ∫ ω, U (X (clock X t ω) ω) ∂μ) := by
  have he := stopped_green hα hh hX hX0 (g := U) (continuous_potential α h continuousOn_const) t
  have hi := integrated_mean hα hh hX hX0 t
  have hsq := (clock_power_integrable hX t 2).div_const (2 : ℝ)
  have hc : Integrable (fun ω => (t : ℝ) * (clock X t ω : ℝ)) μ := by
    simpa using (clock_power_integrable hX t 1).const_mul (t : ℝ)
  simp_rw [path_integral hX] at he
  rw [integral_sub (by exact hi.1.add hsq) hc, integral_add hi.1 hsq, hi.2, integral_div,
    integral_const_mul, clock_mean hα hh hX hX0] at he
  linarith only [he]

/-! ### Removing the time bound -/

private theorem potential_nonneg {g : ℝ → ℝ} (hg : ∀ x ∈ I, 0 ≤ g x) {x : ℝ} (hx : x ∈ I) :
    0 ≤ P g x :=
  intervalIntegral.integral_nonneg zero_le_one fun y hy =>
    mul_nonneg (sweepGreen_nonneg α h hx hy) (hg y hy)

private theorem clock_eventually {ω : Ω} (he : ∃ s, X s ω = 1) :
    ∀ᶠ n : ℕ in atTop, clock X n ω = fixationTime X ω := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (fixationTime X ω)] with n hn
  rw [clock, ite_eq_left he, min_eq_right hn]

-- A uniform second moment rules out paths on which the clock keeps running forever.
private theorem hit_and_memLp (hα : 0 < α) (hh : h ∈ I)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    (∀ᵐ ω ∂μ, ∃ s, X s ω = 1) ∧ MemLp (fun ω => (fixationTime X ω : ℝ)) 2 μ := by
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal ((clock X n ω : ℝ) ^ 2)
  have hf (n : ℕ) : Measurable (f n) :=
    ((NNReal.continuous_coe.measurable.comp (clock_measurable hX n)).pow_const 2).ennreal_ofReal
  have hmono : Monotone f := by
    intro n m hnm ω
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (NNReal.coe_nonneg _)
    rw [NNReal.coe_le_coe]
    have hnm' : (n : ℝ≥0) ≤ m := by exact_mod_cast hnm
    unfold clock
    split
    · exact min_le_min_right _ hnm'
    · exact hnm'
  have hU : ∀ x ∈ I, 0 ≤ U x := fun _ hx => potential_nonneg (fun _ _ => zero_le_one) hx
  have hfin : (∫⁻ ω, ⨆ n, f n ω ∂μ) ≠ ∞ := by
    rw [lintegral_iSup hf hmono]
    refine (lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := 2 * V 0))).ne
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (clock_power_integrable hX n 2)
      (ae_of_all _ fun _ => sq_nonneg _), clock_second hα hh hX hX0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg fun ω =>
        hU _ (hX.1 _ ω)))).trans (sub_le_self _ (integral_nonneg fun ω =>
          potential_nonneg hU (hX.1 _ ω)))) zero_le_two)
  have hm : Measurable fun ω => ⨆ n, f n ω := Measurable.iSup hf
  have hgood := ae_lt_top hm hfin
  have hhit : ∀ᵐ ω ∂μ, ∃ s, X s ω = 1 := by
    filter_upwards [hgood] with ω hω
    by_contra hn
    obtain ⟨n, hn'⟩ := exists_nat_gt ((⨆ k, f k ω).toReal + 1)
    have hle := (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp
      (show f n ω ≤ ⨆ k, f k ω from le_iSup (fun k => f k ω) n)
    rw [clock, ite_eq_right hn, NNReal.coe_natCast] at hle
    nlinarith [ENNReal.toReal_nonneg (a := ⨆ k, f k ω)]
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (clock X n ω : ℝ)) atTop
      (𝓝 (fixationTime X ω : ℝ)) := by
    filter_upwards [hhit] with ω he
    exact tendsto_const_nhds.congr' ((clock_eventually he).mono fun n hn => by simp only [hn])
  have hmeas : AEStronglyMeasurable (fun ω => (fixationTime X ω : ℝ)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ =>
      (NNReal.continuous_coe.measurable.comp (clock_measurable hX n)).aestronglyMeasurable) ht
  refine ⟨hhit, (memLp_two_iff_integrable_sq hmeas).2 ?_⟩
  refine (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin).mono'
    (hmeas.pow 2) ?_
  filter_upwards [hgood, hhit] with ω hω he
  obtain ⟨n, hn⟩ := (clock_eventually he).exists
  rw [Real.norm_of_nonneg (sq_nonneg _), ← hn]
  exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp (le_iSup (fun k => f k ω) n)

private theorem remaining_limit
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hhit : ∀ᵐ ω ∂μ, ∃ s, X s ω = 1) (hT : Integrable (fun ω => (fixationTime X ω : ℝ)) μ)
    {g : ℝ → ℝ} (hg : ContinuousOn g I) (hg1 : g 1 = 0) {a : ℕ → ℝ}
    (ha : ∀ n, ‖a n‖ ≤ 1 + n) :
    Tendsto (fun n : ℕ => a n * ∫ ω, g (X (clock X n ω) ω) ∂μ) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 1 ⟨zero_le_one, le_rfl⟩)
  simp_rw [← integral_const_mul]
  have he : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
  refine he ▸ tendsto_integral_of_dominated_convergence
    (fun ω => (1 + (fixationTime X ω : ℝ)) * B)
    (fun n => ((at_clock_integrable hX hg n).const_mul _).1)
    (((integrable_const _).add hT).mul_const _) ?_ ?_
  · intro n
    filter_upwards [hhit] with ω hw
    rw [norm_mul]
    rcases le_total (fixationTime X ω) (n : ℝ≥0) with hle | hle
    · rw [clock, ite_eq_left hw, min_eq_right hle, clock_hit hX.2.1 hw, hg1, norm_zero, mul_zero]
      positivity
    · have hle' := NNReal.coe_le_coe.mpr hle
      rw [NNReal.coe_natCast] at hle'
      exact mul_le_mul ((ha n).trans (by gcongr)) (hB _ (hX.1 _ _)) (norm_nonneg _) (by positivity)
  · filter_upwards [hhit] with ω hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [clock_eventually hw] with n hn
    rw [hn, clock_hit hX.2.1 hw, hg1, mul_zero]

private theorem moments (hα : 0 < α) (hh : h ∈ I)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    MemLp (fun ω => (fixationTime X ω : ℝ)) 2 μ ∧
      (∫ ω, (fixationTime X ω : ℝ) ∂μ) = U 0 ∧
      (∫ ω, (fixationTime X ω : ℝ) ^ 2 ∂μ) = 2 * V 0 := by
  obtain ⟨hhit, h2⟩ := hit_and_memLp hα hh hX hX0
  have hT := h2.integrable one_le_two
  have hU : ContinuousOn U I := continuous_potential α h continuousOn_const
  have hlim (k : ℕ) (hi : Integrable (fun ω => (fixationTime X ω : ℝ) ^ k) μ) :
      Tendsto (fun n : ℕ => ∫ ω, (clock X n ω : ℝ) ^ k ∂μ) atTop
        (𝓝 (∫ ω, (fixationTime X ω : ℝ) ^ k ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (clock_power_integrable hX n k).1) hi ?_ ?_
    · intro n
      filter_upwards [hhit] with ω hw
      rw [Real.norm_of_nonneg (pow_nonneg (NNReal.coe_nonneg _) _), clock, ite_eq_left hw]
      exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr (min_le_right _ _)) _
    · filter_upwards [hhit] with ω hw
      exact tendsto_const_nhds.congr' ((clock_eventually hw).mono fun n hn => by simp only [hn])
  have hlin := hlim 1 (by simpa using hT)
  have hs := hlim 2 h2.integrable_sq
  simp only [pow_one, clock_mean hα hh hX hX0] at hlin
  simp only [clock_second hα hh hX hX0, NNReal.coe_natCast] at hs
  have rem {g : ℝ → ℝ} (hg : ContinuousOn g I) :
      Tendsto (fun n : ℕ => ∫ ω, P g (X (clock X n ω) ω) ∂μ) atTop (𝓝 0) := by
    simpa using remaining_limit hX hhit hT (continuous_potential α h hg) (potential_one α h)
      (a := fun _ => 1) (fun n => by simp)
  have hw := remaining_limit hX hhit hT hU (potential_one α h) (a := fun n => n)
    (fun n => by simp)
  refine ⟨h2, tendsto_nhds_unique hlin ?_, tendsto_nhds_unique hs ?_⟩
  · simpa using (tendsto_const_nhds (x := U 0)).sub (rem continuousOn_const)
  · simpa using (((tendsto_const_nhds (x := V 0)).sub (rem hU)).sub hw).const_mul 2

/-! ### From the second moment to the triangular variance integral -/

variable (α h)

private theorem mean_zero : U 0 = sweepMeanTime α h := by
  simp [potential, sweepMeanTime]

-- The upper triangle of the iterated potential contributes half the square of the mean.
private theorem triangle : 2 * V 0 - U 0 ^ 2 = sweepTimeVariance α h := by
  let e := entrance α h
  let T (x : ℝ) := ∫ y in x..1, e y
  have hc : Continuous e := continuous_entrance α h
  have hd (x : ℝ) : HasDerivAt T (-e x) x := by
    have he : T = fun z => -(∫ y in (1 : ℝ)..z, e y) :=
      funext fun z => intervalIntegral.integral_symm _ _
    rw [he]
    exact (hc.integral_hasStrictDerivAt 1 x).hasDerivAt.neg
  have ht : Continuous T := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hu : ContinuousOn U I := continuous_potential α h continuousOn_const
  have hT : T 0 = U 0 := by
    simp only [T, potential, mul_one]
    exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun _ hy =>
      (entrance_eq α h hy).symm
  have hs : (∫ x in (0 : ℝ)..1, e x * T x) = U 0 ^ 2 / 2 := by
    have hder (x : ℝ) : HasDerivAt (fun z => -(T z ^ 2) / 2) (e x * T x) x := by
      convert ((hd x).fun_pow 2).neg.div_const 2 using 1
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
      ((hc.mul ht).intervalIntegrable _ _), hT, show T 1 = 0 from intervalIntegral.integral_same]
    ring
  have hsplit (x : ℝ) (hx : x ∈ I) :
      (∫ y in (0 : ℝ)..x, G x y) = U x - T x := by
    have he : T x = ∫ y in x..1, G x y := by
      refine intervalIntegral.integral_congr_Ioo_of_le hx.2 fun y hy => ?_
      have hy0 := hx.1.trans_lt hy.1
      rw [show e y = G 0 y from (entrance_eq α h ⟨hy0, hy.2⟩).symm]
      simp [sweepGreen, hy.1.le, hy0.le]
    have hl := green_interval α h (g := fun _ => 1) continuousOn_const hx le_rfl hx.1 hx.2
    have hr := green_interval α h (g := fun _ => 1) continuousOn_const hx hx.1 hx.2 le_rfl
    rw [he, eq_sub_iff_add_eq]
    simpa only [potential, mul_one] using intervalIntegral.integral_add_adjacent_intervals hl hr
  have hV : V 0 = ∫ x in (0 : ℝ)..1, e x * U x :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => by rw [entrance_eq α h hx]
  rw [hV, sweepTimeVariance]
  have htri : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x, G 0 x * G x y) =
      ∫ x in (0 : ℝ)..1, e x * U x - e x * T x := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
    rw [intervalIntegral.integral_const_mul, hsplit x (Ioo_subset_Icc_self hx),
      entrance_eq α h hx, mul_sub]
  rw [htri, intervalIntegral.integral_sub (f := fun x => e x * U x) (g := fun x => e x * T x)
    ((hc.continuousOn.mul hu).intervalIntegrable_of_Icc zero_le_one)
    ((hc.mul ht).intervalIntegrable _ _), hs]
  ring

end

end Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMoments

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMoments

public section

/-- **Mean and variance of the sweep duration as Green integrals.** For `α > 0` and
`h ∈ [0, 1]`, every sample space `Ω`, filtration `ℱ`, probability measure `μ` and process `X`
solving the martingale problem `IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X`
of the sweep diffusion conditioned to fix, with `X 0 = 0` almost surely, the fixation time
`T* = fixationTime X` is square integrable, `E[T*] = sweepMeanTime α h` and
`V[T*] = sweepTimeVariance α h`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equations (6.3) and (6.4). -/
theorem fixationTime_moments (α h : ℝ) (hα : 0 < α) (hh : h ∈ Icc (0 : ℝ) 1)
    (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    MemLp (fun ω => (fixationTime X ω : ℝ)) 2 μ ∧
      ∫ ω, (fixationTime X ω : ℝ) ∂μ = sweepMeanTime α h ∧
      variance (fun ω => (fixationTime X ω : ℝ)) μ = sweepTimeVariance α h := by
  obtain ⟨h2, hmean, hsq⟩ := moments hα hh hX hX0
  refine ⟨h2, hmean.trans (mean_zero α h), ?_⟩
  rw [variance_eq_sub h2, hmean]
  simp only [Pi.pow_apply, hsq, triangle]

end

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
