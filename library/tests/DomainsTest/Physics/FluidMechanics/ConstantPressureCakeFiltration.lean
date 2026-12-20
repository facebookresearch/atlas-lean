/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.FluidMechanics.ConstantPressureCakeFiltration
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Constant-pressure cake filtration checks

For `A = 2`, `ΔP = 3`, `μ = 3`, `Rₘ = 4`, `α = 3` and `c = 2`, the time law is
`(3/4) * v ^ 2 + 2 * v`. At time seven the two algebraic roots are `2` and `-14/3`, and only
`2` is admissible. The plus-square-root branch starts at zero. Turning off either cake factor
leaves the linear law `2 * v`, so time six corresponds to volume three.
-/

open Domains.Physics.FluidMechanics

local notation "curve" => (fun t : ℝ ↦ (Real.sqrt (4 + 3 * t) - 2) / (3 / 2))

private theorem curve_zero : curve 0 = 0 := by
  have h : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h]

private theorem curve_rate (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt curve (2 * 3 / (3 * (4 + 3 * 2 * curve t / 2))) t := by
  have hD : 0 < 4 + 3 * t := by linarith
  have hS : 0 < Real.sqrt (4 + 3 * t) := Real.sqrt_pos.mpr hD
  have hlinear : HasDerivAt (fun s : ℝ ↦ 4 + 3 * s) 3 t := by
    simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).const_add (4 : ℝ)
  have hres : 4 + 3 * 2 * curve t / 2 = 2 * Real.sqrt (4 + 3 * t) := by ring
  rw [hres]
  convert ((hlinear.sqrt hD.ne').sub_const 2).div_const (3 / 2) using 1
  field_simp [hS.ne']

-- Independent check of the integrated law along a concrete nonconstant-rate trajectory.
example (t : ℝ) (ht : 0 ≤ t) : (3 / 4) * (curve t) ^ 2 + 2 * curve t = t := by
  have hs := Real.sq_sqrt (show 0 ≤ 4 + 3 * t by linarith)
  linear_combination hs / 3

-- Independent checks of the root, strict increase from zero, and rejection of the other root.
example : (3 / 4 : ℝ) * 0 ^ 2 + 2 * 0 < (3 / 4) * 2 ^ 2 + 2 * 2 := by norm_num

example (v : ℝ) : (0 ≤ v ∧ (3 / 4) * v ^ 2 + 2 * v = 7) ↔ v = 2 := by
  constructor
  · rintro ⟨hv, h⟩
    have hfactor : (v - 2) * (3 * v + 14) = 0 := by linear_combination 4 * h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (by linarith))
  · rintro rfl
    norm_num

example : (3 / 4 : ℝ) * (-14 / 3) ^ 2 + 2 * (-14 / 3) = 7 ∧ (-14 / 3 : ℝ) < 0 := by
  norm_num

example : curve 0 = 0 ∧ curve 7 = 2 := by
  refine ⟨curve_zero, ?_⟩
  change (Real.sqrt (4 + 3 * 7) - 2) / (3 / 2) = (2 : ℝ)
  rw [show (4 + 3 * 7 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

-- Independent linear case: the constant rate is one half, and volume three takes six units.
example : HasDerivAt (fun t : ℝ ↦ t / 2) (2 * 3 / (3 * 4)) 6 ∧
    (2 : ℝ) * (6 / 2) = 6 := by
  constructor
  · convert (hasDerivAt_id (6 : ℝ)).div_const 2 using 1 <;> norm_num
  · norm_num

-- Client of the forward law at the closed right endpoint of a nontrivial trajectory.
example : (3 / 4) * (curve 7) ^ 2 + 2 * curve 7 = 7 := by
  obtain ⟨hforward, _, _⟩ := constant_pressure_cake_filtration
    (A := 2) (ΔP := 3) (μ := 3) (Rₘ := 4) (α := 3) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcont : ContinuousOn curve (Set.Icc 0 7) := by
    exact fun t ht ↦ (curve_rate t ht.1).continuousAt.continuousWithinAt
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 7) : 0 ≤ curve t := by
    apply div_nonneg _ (by norm_num)
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith [ht.1]))
  have h := hforward 7 (by norm_num) curve curve_zero hcont hpos
    (fun t ht ↦ curve_rate t ht.1.le) 7 ⟨by norm_num, le_rfl⟩
  norm_num at h ⊢
  exact h

-- Client of both endpoints of the quadratic inverse, and of the order assertion.
example (v : ℝ) :
    StrictMonoOn (fun x : ℝ ↦ (3 / 4) * x ^ 2 + 2 * x) (Set.Ici 0) ∧
      ((0 ≤ v ∧ (3 / 4) * v ^ 2 + 2 * v = 0) ↔ v = 0) ∧
      ((0 ≤ v ∧ (3 / 4) * v ^ 2 + 2 * v = 7) ↔ v = 2) := by
  obtain ⟨_, hmono, hvolume⟩ := constant_pressure_cake_filtration
    (A := 2) (ΔP := 3) (μ := 3) (Rₘ := 4) (α := 3) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₀ := hvolume 0 le_rfl v
  have h₇ := hvolume 7 (by norm_num) v
  have hs₀ : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs₇ : Real.sqrt (25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num at hmono
  norm_num [hs₀, hs₇] at h₀ h₇
  exact ⟨hmono, h₀, h₇⟩

-- Client of the inverse in the linear case, with specific resistance nonzero and concentration zero.
example (v : ℝ) : (0 ≤ v ∧ 2 * v = 6) ↔ v = 3 := by
  obtain ⟨_, _, hvolume⟩ := constant_pressure_cake_filtration
    (A := 2) (ΔP := 3) (μ := 3) (Rₘ := 4) (α := 3) (c := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := hvolume 6 (by norm_num) v
  norm_num at h
  exact h
