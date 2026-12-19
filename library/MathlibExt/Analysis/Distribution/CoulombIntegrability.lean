/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Coulomb integrability for real Schwartz functions on three-space

The inverse norm is integrable on the unit ball in dimension three and bounded by one
outside it. Splitting there gives an integral bound uniform in the centre of the kernel;
this bound also controls the integral on the product space.
-/

@[expose] public section

namespace MathlibExt.Analysis.Distribution

open MeasureTheory
open scoped SchwartzMap

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private noncomputable def nearKernel : ℝ³ → ℝ :=
  (Metric.ball (0 : ℝ³) 1).indicator (fun z ↦ ‖z‖⁻¹)

private theorem integrable_nearKernel : Integrable nearKernel := by
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp)
  · norm_num
  · filter_upwards with z
    simp [Real.rpow_neg_one]
  · exact continuous_id.norm.measurable.inv.aestronglyMeasurable

private theorem kernel_majorant (f : 𝓢(ℝ³, ℝ)) (x z : ℝ³) :
    ‖f x * ‖z‖⁻¹‖ ≤ SchwartzMap.seminorm ℝ 0 0 f * nearKernel z + ‖f x‖ := by
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  by_cases hz : z ∈ Metric.ball 0 1
  · rw [nearKernel, Set.indicator_of_mem hz]
    exact (mul_le_mul_of_nonneg_right (f.norm_le_seminorm ℝ x) (by positivity)).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  · rw [nearKernel, Set.indicator_of_notMem hz, mul_zero, zero_add]
    exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀
      (le_of_not_gt (by simpa [mem_ball_zero_iff] using hz)))

private theorem kernel_uniform (h : 𝓢(ℝ³, ℝ)) (x : ℝ³) :
    Integrable (fun y ↦ h y * ‖x - y‖⁻¹) ∧
    ∫ y, ‖h y * ‖x - y‖⁻¹‖ ≤
      SchwartzMap.seminorm ℝ 0 0 h * (∫ z, nearKernel z) + ∫ y, ‖h y‖ := by
  simp_rw [norm_sub_rev x]
  let B := SchwartzMap.seminorm ℝ 0 0 h
  have hB := (integrable_nearKernel.comp_sub_right x).const_mul B
  have hM := hB.add h.integrable.norm
  have hm : Measurable (fun y ↦ h y * ‖y - x‖⁻¹) :=
    h.continuous.measurable.mul (continuous_id.sub continuous_const).norm.measurable.inv
  have hle := Filter.Eventually.of_forall (f := ae volume) fun y ↦ kernel_majorant h y (y - x)
  refine ⟨hM.mono' hm.aestronglyMeasurable hle, ?_⟩
  calc
    _ ≤ ∫ y, B * nearKernel (y - x) + ‖h y‖ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hM hle
    _ = _ := by rw [integral_add hB h.integrable.norm, integral_const_mul,
      integral_sub_right_eq_self nearKernel x]

private theorem schwartz_product (f g : 𝓢(ℝ³, ℝ)) :
    ∃ h : 𝓢(ℝ³, ℝ), ∀ x, h x = f x * g x :=
  ⟨SchwartzMap.smulLeftCLM ℝ (⇑f) g, fun x ↦ SchwartzMap.smulLeftCLM_apply_apply
    f.hasTemperateGrowth g x⟩

/-- The product of two real Schwartz functions times `‖x - A‖⁻¹` is integrable on
three-space for every `A`. The total inverse is zero at the null singleton `{A}`. -/
theorem schwartz_invNorm_integrable (f g : 𝓢(ℝ³, ℝ)) (A : ℝ³) :
    Integrable (fun x ↦ f x * g x * ‖x - A‖⁻¹) := by
  obtain ⟨h, hh⟩ := schwartz_product f g
  simpa only [hh, norm_sub_rev A] using (kernel_uniform h A).1

/-- Two products of real Schwartz functions, one at each point, times the Coulomb kernel
are integrable on the product of two copies of three-space. On the null diagonal
`{r₁ = r₂}`, the total inverse gives `‖r₁ - r₂‖⁻¹ = 0`. -/
theorem schwartz_coulombKernel_integrable (f g h j : 𝓢(ℝ³, ℝ)) :
    Integrable (fun p : ℝ³ × ℝ³ ↦ (f p.1 * g p.1) * (h p.2 * j p.2 * ‖p.1 - p.2‖⁻¹)) := by
  obtain ⟨a, ha⟩ := schwartz_product f g
  obtain ⟨b, hb⟩ := schwartz_product h j
  simp_rw [← ha, ← hb]
  rw [Measure.volume_eq_prod]
  have hm : Measurable (fun p : ℝ³ × ℝ³ ↦ a p.1 * (b p.2 * ‖p.1 - p.2‖⁻¹)) :=
    (a.continuous.comp continuous_fst).measurable.mul
      ((b.continuous.comp continuous_snd).measurable.mul (continuous_fst.sub continuous_snd
        |>.norm.measurable.inv))
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨Filter.Eventually.of_forall fun x ↦ (kernel_uniform b x).1.const_mul (a x), ?_⟩
  let C := SchwartzMap.seminorm ℝ 0 0 b * (∫ z, nearKernel z) + ∫ y, ‖b y‖
  apply (a.integrable.norm.mul_const C).mono' hm.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards with x
  change ‖∫ y, ‖a x * (b y * ‖x - y‖⁻¹)‖‖ ≤ ‖a x‖ * C
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [norm_mul (a x), integral_const_mul]
  exact mul_le_mul_of_nonneg_left (kernel_uniform b x).2 (norm_nonneg (a x))

end MathlibExt.Analysis.Distribution
