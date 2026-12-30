/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.WaterWavePhaseSpeed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for water-wave phase speeds

Compare two gravity waves and construct a family of deep-water modes.

## i. Overview

At unit gravity and depth, doubling a unit wavenumber decreases the speed. With gravity four
and unit density and tension, an explicit family of modes has its minimum at wavenumber two.

## ii. Key results

Examples only. The second checks all four equations, including decay at infinite depth.

## iii. Table of contents

* A. Strict comparison
* B. An attained minimum

## iv. References

* `PhyslibExt.EarthScience.WaterWavePhaseSpeed`
-/

open EarthScience Filter Real Set Topology

/-! ## A. Strict comparison -/

example : √(tanh 2 / 2) < √(tanh 1) := by
  have h := (gravity_wave_phase_speed (g := 1) (H := 1) one_pos one_pos).2
  simpa only [mul_one, div_one, div_mul_eq_mul_div, one_mul] using h (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 2 by norm_num) (by norm_num)

/-! ## B. An attained minimum -/

example : IsMinOn (fun k : ℝ => √(4 * k + k ^ 3) / k) (Ioi 0) 2 ∧
    √(4 * 2 + 2 ^ 3 : ℝ) / 2 = 2 := by
  let ω (k : ℝ) := √(4 * k + k ^ 3)
  have h := minimum_capillary_gravity_speed (g := 4) (ρ := 1) (γ := 1)
    (by norm_num) one_pos one_pos ω (by
      intro k hk
      let b := ω k / k
      have hw : ω k ^ 2 = 4 * k + k ^ 3 := sq_sqrt (by positivity)
      refine ⟨sqrt_pos.mpr (by positivity), 1, b, one_ne_zero, ?_⟩
      intro θ η φ
      have hx (x t : ℝ) : HasDerivAt (fun y => θ y t) k x := by
        have hd := ((hasDerivAt_id' x).const_mul k).sub (hasDerivAt_const x (ω k * t))
        simp at hd
        exact hd
      have hz (z : ℝ) : HasDerivAt (fun y => exp (k * y)) (exp (k * z) * k) z := by
        simpa only [mul_one] using ((hasDerivAt_id' z).const_mul k).exp
      have hφx (x z t : ℝ) : deriv (fun y => φ y z t) x =
          b * exp (k * z) * (cos (θ x t) * k) :=
        ((hx x t).sin.const_mul (b * exp (k * z))).deriv
      have hφz (x z t : ℝ) : deriv (fun y => φ x y t) z =
          b * (exp (k * z) * k) * sin (θ x t) :=
        (((hz z).const_mul b).mul_const (sin (θ x t))).deriv
      refine ⟨?_, ?_, ?_⟩
      · intro x z t _
        rw [funext fun y => hφx y z t, funext fun y => hφz x y t,
          (((hx x t).cos.mul_const k).const_mul (b * exp (k * z))).deriv,
          ((((hz z).mul_const k).const_mul b).mul_const (sin (θ x t))).deriv]
        ring
      · intro x t
        simp only [hφx, hφz]
        have he : Tendsto (fun z => exp (k * z)) atBot (𝓝 0) :=
          tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hk).mpr tendsto_id)
        simpa using ((he.const_mul b).mul_const (cos (θ x t) * k)).prodMk_nhds
          (((he.mul_const k).const_mul b).mul_const (sin (θ x t)))
      · intro x t
        have ht : HasDerivAt (θ x) (-(ω k)) t := by
          simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (ω k)).const_sub (k * x)
        constructor
        · rw [hφz]
          convert ht.cos.const_mul 1 using 1
          simp [b]
          field_simp
        · have hxx : deriv (deriv (fun y => η y t)) x = -(cos (θ x t) * k ^ 2) := by
            have hηx : deriv (fun y => η y t) = fun y => 1 * (-sin (θ y t) * k) :=
              funext fun y => ((hx y t).cos.const_mul 1).deriv
            rw [hηx]
            refine (((hx x t).sin.neg.mul_const k).const_mul 1).deriv.trans ?_
            ring
          rw [hxx]
          convert ht.sin.const_mul (b * exp (k * 0)) using 1
          simp [η, b]
          field_simp
          linear_combination cos (θ x t) * hw)
  obtain ⟨-, -, hmin, hvalue⟩ := h
  have hloc : 1 / √(1 / ((1 : ℝ) * 4)) = 2 := by norm_num [sqrt_div]
  rw [hloc] at hmin hvalue
  refine ⟨hmin, hvalue.trans ?_⟩
  have hroot := Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 2 by norm_num) (by decide : 4 ≠ 0)
  norm_num [one_div] at hroot ⊢
