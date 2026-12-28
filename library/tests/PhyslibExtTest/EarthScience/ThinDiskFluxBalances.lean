/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.ThinDiskFluxBalances
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checks for radial transport in a thin disk

The first disk gains mass from an inward flow. In the second disk the gas flows outward
with constant specific angular momentum.
-/

open EarthScience Set

-- For R,t > 0 take σ = t and u = -R/(2t). Then F = -πR² and the torque grows with R.
example :
    IsThinDiskFluxBalance (Ioi 0) (Ioi 0) (fun R => R⁻¹)
      (fun x => x.2) (fun x => -x.1 / (2 * x.2))
      (fun x => Real.pi / 3 * x.1 ^ 3) (fun x => Real.pi * x.1 ^ 2) := by
  refine ⟨isOpen_Ioi, ordConnected_Ioi, isOpen_Ioi, ordConnected_Ioi, Subset.rfl,
    ?_, fun _ hr => inv_pos.mpr hr, contDiffOn_snd, ?_, ?_, ?_⟩
  · exact contDiffOn_id.fun_inv fun r hr => (show 0 < r from hr).ne'
  · apply ContDiffOn.fun_div
    · exact contDiffOn_fst.neg
    · exact contDiffOn_const.mul contDiffOn_snd
    · intro x hx
      exact (mul_pos two_pos (show 0 < x.2 from hx.2)).ne'
  · exact contDiffOn_const.mul (contDiffOn_fst.pow 3)
  intro R hR t ht
  have hF (r : ℝ) : 2 * Real.pi * r * t * (-r / (2 * t)) = -Real.pi * r ^ 2 := by
    have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
    field_simp
  have hh : EqOn (fun r : ℝ => r ^ 2 * r⁻¹) (fun r => r) (Ioi 0) := by
    intro r hr
    change r ^ 2 * r⁻¹ = r
    rw [sq, mul_assoc, mul_inv_cancel₀ (show 0 < r from hr).ne', mul_one]
  have dF := ((hasDerivAt_id' R).fun_pow 2).const_mul (-Real.pi)
  have dG := ((hasDerivAt_id' R).fun_pow 3).const_mul (Real.pi / 3)
  refine ⟨ht, ?_, ?_, ?_⟩
  · rw [funext hF, dF.deriv, (hasDerivAt_id' t).deriv]
    norm_num
    ring
  · change 2 * Real.pi * R * t * (-R / (2 * t)) * deriv (fun r : ℝ => r ^ 2 * r⁻¹) R =
      -deriv (fun r : ℝ => Real.pi / 3 * r ^ 3) R
    rw [hF, hh.deriv isOpen_Ioi hR, (hasDerivAt_id' R).deriv, dG.deriv]
    norm_num
    ring
  · change Real.pi * R ^ 2 = -(2 * Real.pi * R * t * (-R / (2 * t)))
    rw [hF]
    ring

-- With h = 1 and constant torque, a nonzero outward flux gives a negative accretion rate.
example :
    IsThinDiskFluxBalance (Ioi 0) (Ioi 0) (fun R => (R ^ 2)⁻¹)
      (fun _ => 1) (fun x => x.1⁻¹) (fun _ => 1) (fun _ => -(2 * Real.pi)) := by
  refine ⟨isOpen_Ioi, ordConnected_Ioi, isOpen_Ioi, ordConnected_Ioi, Subset.rfl,
    ?_, ?_, contDiffOn_const, ?_, contDiffOn_const, ?_⟩
  · exact (contDiffOn_id.pow 2).fun_inv fun r hr => (pow_pos (show 0 < r from hr) 2).ne'
  · exact fun _ hr => inv_pos.mpr (pow_pos hr 2)
  · exact contDiffOn_fst.fun_inv fun x hx => (show 0 < x.1 from hx.1).ne'
  intro R hR t _
  have hF : EqOn (fun r : ℝ => 2 * Real.pi * r * 1 * r⁻¹) (fun _ => 2 * Real.pi) (Ioi 0) := by
    intro r hr
    change 2 * Real.pi * r * 1 * r⁻¹ = 2 * Real.pi
    rw [mul_one, mul_assoc, mul_inv_cancel₀ (show 0 < r from hr).ne', mul_one]
  have hh : EqOn (fun r : ℝ => r ^ 2 * (r ^ 2)⁻¹) (fun _ => 1) (Ioi 0) :=
    fun r hr => mul_inv_cancel₀ (pow_pos (show 0 < r from hr) 2).ne'
  refine ⟨zero_lt_one, ?_, ?_, ?_⟩
  · rw [hF.deriv isOpen_Ioi hR]
    simp
  · rw [hh.deriv isOpen_Ioi hR]
    simp
  · exact congrArg (fun x : ℝ => -x) (hF hR).symm
