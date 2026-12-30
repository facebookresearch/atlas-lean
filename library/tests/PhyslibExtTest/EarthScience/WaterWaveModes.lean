/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.WaterWaveModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Finite-depth modes at unit scales

Test both pure directions in a cubic tank and exhibit a travelling wave with surface tension.

## i. Overview

The tank tests use a corner of the free surface and a side wall. In the unbounded strip
we set `g = H = ρ = γ = k = 1`, `a = tanh 1` and `b = ω = √(2 tanh 1)` and verify the
entire mode hypothesis rather than assuming its boundary equations.

## ii. Key results

Examples only.

## iii. Table of contents

* A. Longitudinal and transverse modes
* B. A travelling capillary–gravity wave

## iv. References

* `PhyslibExt.EarthScience.WaterWaveModes`
-/

open EarthScience Real Set

/-! ## A. Longitudinal and transverse modes -/

example :
    let ω := √(π * tanh π)
    HasDerivAt (fun t => -1 / ω * sin (ω * t)) (-1) 0 := by
  obtain ⟨-, -, -, -, -, htop, -, -⟩ := rectangular_tank_sloshing one_pos one_pos one_pos one_pos
    1 0 (Or.inl one_ne_zero) one_ne_zero
  have ht := (htop 0 (left_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one) 0).2.2
  simpa [(cosh_pos _).ne'] using ht

example (t : ℝ) :
    let ω := √(π * tanh π)
    HasDerivAt (fun y => -1 / ω * cos (π * y) * sin (ω * t)) 0 1 := by
  obtain ⟨-, -, -, -, -, -, -, hwall⟩ := rectangular_tank_sloshing one_pos one_pos one_pos one_pos
    0 1 (Or.inr one_ne_zero) one_ne_zero
  have hy := (hwall 0 (left_mem_Icc.mpr zero_le_one) 0 (right_mem_Icc.mpr (by norm_num)) t).2
  simpa [(cosh_pos _).ne'] using hy

/-! ## B. A travelling capillary–gravity wave -/

example :
    let ω := √(2 * tanh 1)
    ω ^ 2 = 2 * tanh 1 := by
  intro ω
  have ht : 0 < tanh 1 := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr one_pos) (cosh_pos _)
  have hω : 0 < ω := sqrt_pos.mpr (by positivity)
  suffices ω ^ 2 = 1 * 1 * (1 + √(1 / (1 * 1)) ^ 2 * 1 ^ 2) * tanh (1 * 1) by
    norm_num at this
    exact this
  apply capillary_gravity_dispersion (b := ω) one_pos one_pos one_pos one_pos one_pos hω ht.ne'
  simp only [one_mul, div_one]
  have dz (z : ℝ) := (((hasDerivAt_id' z).add_const 1).cosh.div_const (cosh 1)).const_mul ω
  have dx (x t : ℝ) : HasDerivAt (fun u => u - ω * t) 1 x := by
    simpa using (hasDerivAt_id' x).fun_sub (hasDerivAt_const x (ω * t))
  have dt (x t : ℝ) := ((hasDerivAt_id' t).const_mul ω).const_sub x
  have hc : cosh 1 ≠ 0 := (cosh_pos _).ne'
  refine ⟨by fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    fun_prop
  · intro t
    apply ContDiff.contDiffOn
    fun_prop
  · intro x z t _
    let C := ω * (cosh (z + 1) / cosh 1)
    rw [funext fun u => ((dx u t).sin.const_mul C).deriv,
      funext fun u => ((dz u).mul_const (sin (x - ω * t))).deriv,
      (((dx x t).cos.mul_const 1).const_mul C).deriv,
      ((((((hasDerivAt_id' z).add_const 1).sinh.mul_const 1).div_const (cosh 1)).const_mul
        ω).mul_const (sin (x - ω * t))).deriv]
    unfold C
    ring
  · intro x t
    exact ((dz (-1)).mul_const (sin (x - ω * t))).congr_deriv (by simp)
  intro x t
  constructor
  · refine ((dt x t).cos.const_mul (tanh 1)).congr_deriv ?_
    rw [((dz 0).mul_const (sin (x - ω * t))).deriv, zero_add, tanh_eq_sinh_div_cosh]
    ring
  · refine ((dt x t).sin.const_mul (ω * (cosh (0 + 1) / cosh 1))).congr_deriv ?_
    rw [funext fun u => ((dx u t).cos.const_mul (tanh 1)).deriv,
      (((dx x t).sin.fun_neg.mul_const 1).const_mul (tanh 1)).deriv, zero_add, div_self hc]
    have hω₂ : ω ^ 2 = 2 * tanh 1 := sq_sqrt (by positivity)
    linear_combination -cos (x - ω * t) * hω₂
