/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.HomogenizedField.TwoScale
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # Tests of two-scale kernels and firing laws -/

open Domains.Biology.Neuroscience.HomogenizedField MeasureTheory Set Real
open scoped BoundedContinuousFunction NNReal

noncomputable section

namespace HomogenizedFieldTest

private def boxDensity (scale : C(UnitAddCircle, ℝ)) (h : ∀ y, 0 < scale y) : Projection where
  shape := (Icc (-(1 / 2)) (1 / 2)).indicator (fun _ => 1)
  measurable := measurable_const.indicator measurableSet_Icc
  nonneg _ := indicator_nonneg (fun _ _ => zero_le_one) _
  integrable := (integrable_indicator_iff measurableSet_Icc).2 (by simp)
  mass := by rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]; norm_num
  scale := scale
  pos := h

/-- Unit-width projection with a symmetric uniform line density. -/
public def flat : Projection := boxDensity (ContinuousMap.const _ 1) fun _ => zero_lt_one

/-- Projection with the same uniform density and positive phase-dependent width. -/
public def varying : Projection := boxDensity
  ⟨fun y => 2 + (AddCircle.toCircle y : ℂ).re, continuous_const.add
    (Complex.continuous_re.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle))⟩
  fun y => by
    have h := (abs_le.mp (Complex.abs_re_le_norm (AddCircle.toCircle y))).1
    simp only [Circle.norm_coe] at h
    change 0 < 2 + (AddCircle.toCircle y : ℂ).re
    linarith

private theorem different_widths : varying.scale 0 = 3 ∧
    varying.scale ((↑(1 / 2 : ℝ)) : UnitAddCircle) = 1 := by
  change 2 + (AddCircle.toCircle (0 : UnitAddCircle) : ℂ).re = 3 ∧ _
  constructor
  · norm_num
  · change 2 + (AddCircle.toCircle (↑(1 / 2 : ℝ) : UnitAddCircle) : ℂ).re = 1
    rw [AddCircle.toCircle_apply_mk, div_one, show 2 * π * (1 / 2) = π by ring,
      Circle.coe_exp, Complex.exp_pi_mul_I]
    norm_num

private theorem varying_peak : varying.kernel (0, 0) ≠
    varying.kernel (0, (↑(1 / 2 : ℝ) : UnitAddCircle)) := by
  simp only [Projection.kernel, different_widths.1, different_widths.2, zero_div, div_one]
  norm_num [varying, boxDensity, indicator_of_mem]

private theorem flat_exact : flat.error = 0 := by
  have hm (x : ℝ) : flat.mean x = flat.kernel (x, 0) := by
    change (∫ _y : UnitAddCircle, flat.kernel (x, 0)) = _
    simp [integral_const, Measure.real, AddCircle.measure_univ]
  change (∫ z : Site, |flat.kernel z - flat.mean z.1|) = 0
  simp_rw [hm]
  simp [Projection.kernel, flat, boxDensity]

/-- Test firing law with constant value `c ∈ [0,1]`. -/
@[expose] public def constantLaw (c : ℝ) (hc : c ∈ Icc 0 1) : FiringLaw :=
  ⟨fun _ => c, fun _ => hc, 0, LipschitzWith.const c⟩

/-- A constant firing rate in `[0,1]` gives that input for either normalized projection kernel. -/
public theorem constant_input (k : Projection) (a : Bool) (u : Site →ᵇ ℝ) (z : Site)
    (c : ℝ) (hc : c ∈ Icc 0 1) : k.input a (constantLaw c hc) u z = c := by
  change (∫ w : Site, k.weight a w * c) = c
  rw [integral_mul_const, k.weight_mass, one_mul]

/-- Logistic firing law with steepness two and threshold zero. -/
@[expose] public def logistic : FiringLaw := FiringLaw.ofDerivative sigmoid 2 0
  (fun x => ⟨sigmoid_nonneg x, sigmoid_le_one x⟩) differentiable_sigmoid
  (fun x => by rw [deriv_sigmoid]; exact mul_nonneg (sigmoid_nonneg _) (sub_nonneg.mpr
    (sigmoid_le_one _))) ⟨1, by
    rintro _ ⟨x, rfl⟩; rw [deriv_sigmoid]
    exact (mul_le_of_le_one_right (sigmoid_nonneg x) (by linarith [sigmoid_nonneg x])).trans
      (sigmoid_le_one x)⟩

/-- The logistic test rate is strictly larger at one than at zero. -/
public theorem logistic_active : logistic.rate 0 < logistic.rate 1 := by
  apply sigmoid_lt; norm_num

end HomogenizedFieldTest
