/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.PointValueFromWeightedIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open WantedExt.Analysis.Calculus.PointValueFromWeightedIntegralWanted

namespace MathlibExtTest.Analysis.Calculus.PointValueFromWeightedIntegral

-- Direct instantiation for uniform weight `w = 1` and complex-valued linear function
-- `u t = (t : ℂ) + Complex.I`.
example {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let u : ℝ → ℂ := fun t ↦ (t : ℂ) + Complex.I
    let K : ℝ → ℝ := fun t ↦
      if t ≤ x then ∫ _ in (0 : ℝ)..t, (1 : ℝ) else -∫ _ in t..1, (1 : ℝ)
    u x - ∫ t in (0 : ℝ)..1, ((1 : ℝ) : ℂ) * u t =
      ∫ t in (0 : ℝ)..1, (K t : ℂ) * deriv u t := by
  exact sub_integral_mul_eq_integral_kernel_mul_deriv continuousOn_const (by simp)
    ((Complex.ofRealCLM.contDiff.contDiffOn).add contDiffOn_const) hx

-- Concrete evaluation for uniform weight `w = 1` and `u t = (t : ℂ) + Complex.I`.
example {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let K : ℝ → ℝ := fun t ↦
      if t ≤ x then ∫ _ in (0 : ℝ)..t, (1 : ℝ) else -∫ _ in t..1, (1 : ℝ)
    ∫ t in (0 : ℝ)..1, (K t : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ) + Complex.I) t =
      (x : ℂ) - 1 / 2 := by
  intro K
  have h := sub_integral_mul_eq_integral_kernel_mul_deriv (w := fun _ ↦ (1 : ℝ))
    continuousOn_const (by simp)
    (u := fun s : ℝ ↦ (s : ℂ) + Complex.I)
    ((Complex.ofRealCLM.contDiff.contDiffOn).add contDiffOn_const) hx
  rw [← h]
  have hint : ∫ t in (0 : ℝ)..1, ((1 : ℝ) : ℂ) * ((t : ℂ) + Complex.I) =
      (1 / 2 : ℂ) + Complex.I := by
    simp only [Complex.ofReal_one, one_mul]
    rw [intervalIntegral.integral_add
      (Complex.continuous_ofReal.intervalIntegrable _ _) intervalIntegrable_const]
    rw [intervalIntegral.integral_ofReal, integral_id, intervalIntegral.integral_const]
    norm_num
  rw [hint]
  ring

-- Non-uniform weight `w t = 2 * t` and quadratic function `u t = (t : ℂ) ^ 2` at `x = 1 / 2`.
example :
    let w : ℝ → ℝ := fun t ↦ 2 * t
    let u : ℝ → ℂ := fun t ↦ (t : ℂ) ^ 2
    let K : ℝ → ℝ := fun t ↦
      if t ≤ 1 / 2 then ∫ s in (0 : ℝ)..t, w s else -∫ s in t..1, w s
    ∫ t in (0 : ℝ)..1, (K t : ℂ) * deriv u t = -(1 / 4 : ℂ) := by
  intro w u K
  have hw_int : ∫ s in (0 : ℝ)..1, w s = 1 := by
    dsimp only [w]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hu : ContDiffOn ℝ 1 u (Set.Icc 0 1) :=
    (Complex.ofRealCLM.contDiff.pow 2).contDiffOn
  have h := sub_integral_mul_eq_integral_kernel_mul_deriv (w := w)
    (continuousOn_const.mul continuousOn_id) hw_int hu (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
  rw [← h]
  have hwu : ∫ t in (0 : ℝ)..1, (w t : ℂ) * u t = (1 / 2 : ℂ) := by
    have : (fun t : ℝ ↦ (w t : ℂ) * u t) = fun t : ℝ ↦ ((2 * t ^ 3 : ℝ) : ℂ) := by
      ext t; simp [w, u]; ring
    rw [this, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      integral_pow]
    norm_num
  rw [hwu]
  norm_num [u]

-- Boundary endpoints `x = 0` and `x = 1` hold without separate hypotheses.
example {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1))
    (hw_int : ∫ s in (0 : ℝ)..1, w s = 1)
    {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1)) :
    let K0 : ℝ → ℝ := fun t ↦
      if t ≤ 0 then ∫ s in (0 : ℝ)..t, w s else -∫ s in t..1, w s
    let K1 : ℝ → ℝ := fun t ↦
      if t ≤ 1 then ∫ s in (0 : ℝ)..t, w s else -∫ s in t..1, w s
    u 0 - ∫ t in (0 : ℝ)..1, (w t : ℂ) * u t =
      ∫ t in (0 : ℝ)..1, (K0 t : ℂ) * deriv u t ∧
    u 1 - ∫ t in (0 : ℝ)..1, (w t : ℂ) * u t =
      ∫ t in (0 : ℝ)..1, (K1 t : ℂ) * deriv u t :=
  ⟨sub_integral_mul_eq_integral_kernel_mul_deriv hw hw_int hu
      (Set.left_mem_Icc.mpr zero_le_one),
   sub_integral_mul_eq_integral_kernel_mul_deriv hw hw_int hu
      (Set.right_mem_Icc.mpr zero_le_one)⟩

end MathlibExtTest.Analysis.Calculus.PointValueFromWeightedIntegral
