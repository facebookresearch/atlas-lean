/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.GlenBed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shallow-ice flux checks

The bed and the thickness can contribute different components of the surface slope.

## i. Overview

At time one and the origin, the bed $3x_0$ and thickness $4x_1+t$ give unit thickness,
slope $(3,4)$ and Euclidean slope norm five. In the second example the two slopes cancel.

## ii. Key results

The first example checks the sign, both components and the norm. The second checks the
exponent-zero convention when the surface is flat.

## iii. Table of contents

- A. Inclined and flat surfaces

## iv. References

- `PhyslibExt.EarthScience.GlenBed`
-/

open EarthScience.GlenBed
open MathlibExt.Probability.FokkerPlanck (grad pderiv)

local notation "Plane" => (Fin 2 → ℝ)

/-! ## A. Inclined and flat surfaces -/

/-- With stress exponent two, rate factor two, and unit density and gravity, the flux at the
origin is $-5$ times the surface slope $(3,4)$. -/
example :
    let q := flux (fun x => 3 * x 0) (fun t x => 4 * x 1 + t) 2 1 1 2 1 0
    q 0 = -15 ∧ q 1 = -20 := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (0 : Plane)).const_mul 3).fun_add
    (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (0 : Plane)).const_mul 4).add_const 1)
  let v := slope (fun x => 3 * x 0) (fun t x => 4 * x 1 + t) 1 0
  have hv : v 0 = 3 ∧ v 1 = 4 := by norm_num [v, slope, grad, pderiv, hd.fderiv]
  have hnorm : ‖v‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hv.1, hv.2,
      Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  intro q
  dsimp only [v] at hv hnorm
  norm_num [q, flux, hnorm, PiLp.smul_apply, hv.1, hv.2]

/-- At the origin the thickness is two. The fixed bed and the thickness cancel in the
surface gradient, so even for exponent one the flux is zero. -/
example :
    let b : Plane → ℝ := fun x => x 0
    let h : ℝ → Plane → ℝ := fun _ x => 2 - x 0
    ‖slope b h 1 0‖ ^ ((1 : ℝ) - 1) = 1 ∧ flux b h 1 1 1 1 1 0 = 0 := by
  intro b h
  have flat : (fun y => b y + h 1 y) = fun _ => 2 := by funext y; dsimp [b, h]; ring
  have hz : slope b h 1 0 = 0 := by
    ext i
    simp [slope, grad, pderiv, flat]
  simp [flux, hz]
