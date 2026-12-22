/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.CauchyPoisson
import MathlibExt.Analysis.Distribution.GaussianSchwartz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-!
# Tests of the Cauchy–Poisson solution

At the centre of a Gaussian disturbance the surface starts at rest but the potential changes.

## i. Overview

Take `g = 2` and `f(s) = exp(-s²)`. Check the normalisation of the inversion and the
one-sided time derivatives at the surface, then the Laplace equation below the surface.

## ii. Key results

The initial derivatives of elevation and potential are `0` and `2`, respectively.

## iii. Table of contents

* A. Gaussian data

## iv. References

* `PhyslibExt.FluidDynamics.CauchyPoisson`
* `MathlibExt.Analysis.Distribution.GaussianSchwartz`

## A. Gaussian data
-/

open FluidDynamics Real Set MeasureTheory
open MathlibExt.Analysis.Distribution.GaussianSchwartzWanted

example :
    let B := fun k x => ∫ s : ℝ, exp (-s ^ 2) * cos (k * (x - s))
    let η := fun t => 1 / π * ∫ k in Ioi (0 : ℝ), B k 0 * cos (√(2 * k) * t)
    let φ := fun x y t => 2 / π * ∫ k in Ioi (0 : ℝ),
      B k x * exp (k * y) * (sin (√(2 * k) * t) / √(2 * k))
    η 0 = 1 ∧ HasDerivWithinAt (φ 0 0) 2 (Ici 0) 0 ∧ HasDerivWithinAt η 0 (Ici 0) 0 ∧
      deriv (fun x => deriv (fun r => φ r (-1) 1) x) 0 +
        deriv (fun y => derivWithin (fun r => φ 0 r 1) (Iic 0) y) (-1) = 0 := by
  intro B η φ
  obtain ⟨f, hf⟩ := gaussian_mem_schwartz (E := ℝ)
  have he (s : ℝ) : f s = exp (-s ^ 2) := by rw [hf, Real.norm_eq_abs, sq_abs]
  have h0 := cauchyPoisson_initialElevation f (g := 2) (by norm_num) 0 0 le_rfl
  have h1 := cauchyPoisson_initialElevation f (g := 2) (by norm_num) 0 1 one_pos.le
  simp only [he] at h0 h1
  obtain ⟨_, _, _, hp, hv, hi, hrest⟩ := h0
  have hη : η 0 = 1 := hi.trans (by norm_num)
  have hφ : HasDerivWithinAt (φ 0 0) (2 * η 0) (Ici 0) 0 := hp
  rw [hη, mul_one] at hφ
  have hy : HasDerivWithinAt (fun r => φ 0 r 0) 0 (Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem hrest le_rfl
  refine ⟨hη, hφ, ?_, (h1.2.1 (-1) (by norm_num)).2.2⟩
  exact hv.congr_deriv (by rw [hy.derivWithin (uniqueDiffWithinAt_Iic 0), neg_zero])
