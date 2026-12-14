/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.TwoStreamSchwarzschild
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Two-stream grey Schwarzschild equations checks

Concrete consumers of `PhyslibExt.EarthScience.TwoStreamSchwarzschild`: the trivial all-zero
solution (zero blackbody flux, zero fluxes), which is a solution, is in pure radiative
equilibrium, and meets the surface boundary condition with zero absorbed solar flux; the pure
radiative-equilibrium solution with `σ = 1`, `τ0 = 1` and absorbed solar flux `2`, whose
fluxes are `Ip(τ) = 2 + τ` and `Im(τ) = τ`, with the swapped pair as a non-solution; and the
Eddington scaling at a concrete optical depth.

## i. Overview

These are elaboration and non-vacuity checks, not new results.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. The trivial all-zero solution
- B. The pure radiative-equilibrium solution

## iv. References

- `PhyslibExt.EarthScience.TwoStreamSchwarzschild`
-/

open EarthScience.TwoStreamSchwarzschild

/-- The all-zero profiles solve the equations with zero temperature: both derivatives are
`0 - 0 = 0`. -/
example : IsSolution (0 : ℝ) (fun _ => (0 : ℝ)) (1 : ℝ) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) where
  contDiffOn_Ip := contDiffOn_const
  contDiffOn_Im := contDiffOn_const
  hasDerivWithinAt_Ip := fun τ _ => by
    simpa using (hasDerivAt_const τ (0 : ℝ)).hasDerivWithinAt
  hasDerivWithinAt_Im := fun τ _ => by
    simpa using (hasDerivAt_const τ (0 : ℝ)).hasDerivWithinAt

/-- The net flux of the all-zero profiles is identically `0`. -/
example : netFlux (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
  funext τ; simp [netFlux]

/-- The all-zero profiles are in pure radiative equilibrium: the net flux `0` has derivative
`0`. -/
example : IsPureRadiativeEquilibrium (1 : ℝ) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
  intro τ _
  have h : netFlux (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
    funext τ; simp [netFlux]
  rw [h]
  exact (hasDerivAt_const τ (0 : ℝ)).hasDerivWithinAt

/-- The all-zero profiles meet the surface boundary condition with zero surface temperature
and zero absorbed solar flux. -/
example :
    IsSurfaceBoundaryCondition (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ)
      (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) where
  Bs_eq := by norm_num
  Im_zero := rfl
  Ip_surface := rfl
  surface_balance := by norm_num

/-- The Eddington scaling at `τv = 2` gives `τ = 3`. -/
example : eddingtonOpticalDepth (2 : ℝ) = 3 := by
  unfold eddingtonOpticalDepth; norm_num

/-! ## B. The pure radiative-equilibrium solution -/

/-- The fourth power of `x ^ (1 / 4)` is `x` for `x ≥ 0`. -/
private lemma rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- With `σ = 1` and `T(τ) = (1 + τ)^{1/4}` (so `B(τ) = 1 + τ`), the profiles
`Ip(τ) = 2 + τ`, `Im(τ) = τ` solve the equations on `[0, 1]`: both derivatives are
`(2 + τ) - (1 + τ) = -τ + (1 + τ) = 1`. -/
example : IsSolution 1 (fun τ => (1 + τ) ^ (1 / 4 : ℝ)) 1 (fun τ => 2 + τ) (fun τ => τ) where
  contDiffOn_Ip := ContDiffOn.add contDiffOn_const contDiffOn_id
  contDiffOn_Im := contDiffOn_id
  hasDerivWithinAt_Ip τ hτ := by
    rw [rpow_quarter_pow_four (by linarith [hτ.1])]
    convert ((hasDerivAt_id' τ).const_add 2).hasDerivWithinAt using 1
    ring
  hasDerivWithinAt_Im τ hτ := by
    rw [rpow_quarter_pow_four (by linarith [hτ.1])]
    convert (hasDerivAt_id' τ).hasDerivWithinAt using 1
    ring

/-- The upward and downward fluxes of that solution cannot be swapped: `Ip(τ) = τ` would need
`dIp/dτ = τ - (1 + τ) = -1` at `τ = 0`, not `1`. -/
example : ¬ IsSolution 1 (fun τ => (1 + τ) ^ (1 / 4 : ℝ)) 1 (fun τ => τ) (fun τ => 2 + τ) := by
  intro h
  have h1 := h.hasDerivWithinAt_Ip 0 ⟨le_rfl, zero_le_one⟩
  have h2 := (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
  have := (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ h1 h2
  rw [rpow_quarter_pow_four (by norm_num)] at this
  norm_num at this

/-- The net upward flux of that solution is the absorbed solar flux `2` at every depth. -/
example : netFlux (fun τ : ℝ => 2 + τ) (fun τ => τ) = fun _ => 2 := by
  funext τ; simp [netFlux]

/-- That solution is in pure radiative equilibrium. -/
example : IsPureRadiativeEquilibrium 1 (fun τ : ℝ => 2 + τ) (fun τ => τ) := by
  intro τ _
  have h : netFlux (fun τ : ℝ => 2 + τ) (fun τ => τ) = fun _ => (2 : ℝ) := by
    funext τ; simp [netFlux]
  rw [h]
  exact (hasDerivAt_const τ (2 : ℝ)).hasDerivWithinAt

/-- That solution meets the surface boundary condition with absorbed solar flux `F0 = 2`,
surface blackbody flux `Bs = 3` and surface temperature `Ts = 3^{1/4}`: `Im(0) = 0`,
`Ip(1) = 3 = 2 + Im(1)`. -/
example :
    IsSurfaceBoundaryCondition 1 ((3 : ℝ) ^ (1 / 4 : ℝ)) 2 3 1
      (fun τ : ℝ => 2 + τ) (fun τ => τ) where
  Bs_eq := by rw [rpow_quarter_pow_four (by norm_num)]; norm_num
  Im_zero := rfl
  Ip_surface := by norm_num
  surface_balance := by norm_num
