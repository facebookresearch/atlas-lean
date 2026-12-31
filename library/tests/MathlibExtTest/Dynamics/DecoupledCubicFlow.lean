/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.DecoupledCubicFlow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Time domains and exact values for the decoupled cubic flow -/

open Set MathlibExt.Dynamics
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane)

namespace MathlibExtTest.Dynamics.DecoupledCubicFlow

-- Outside the strip, a competing solution needs only a right derivative at zero.
example (z : ℝ → Plane) (hz : z 0 = !₂[2, 4])
    (h : IsIntegralCurveOn z (fun _ q => !₂[q 0 * (1 - q 0 ^ 2), -q 1]) (Ici 0)) :
    z (Real.log 2) = !₂[4 / Real.sqrt 13, 2] := by
  have heq := (decoupledCubicFlow_unique !₂[2, 4]).2.2.1 z hz h
  rw [heq (show Real.log 2 ∈ Ici (0 : ℝ) from Real.log_nonneg (by norm_num))]
  have he : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hd : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = -Real.log 2 + -Real.log 2 by ring, Real.exp_add, he]
    norm_num
  change !₂[2 / Real.sqrt (2 ^ 2 + (1 - 2 ^ 2) * Real.exp (-2 * Real.log 2)),
    4 * Real.exp (-Real.log 2)] = _
  rw [he, hd, show (2 : ℝ) ^ 2 + (1 - 2 ^ 2) * (1 / 4) = 13 / 2 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num), div_div_eq_mul_div]
  norm_num

-- A negative initial abscissa retains its sign when traced backwards inside the strip.
example (z : ℝ → Plane) (hz : z 0 = !₂[-1 / 2, 1])
    (h : IsIntegralCurve z (fun _ q => !₂[q 0 * (1 - q 0 ^ 2), -q 1])) :
    z (-Real.log 2) = !₂[-1 / Real.sqrt 13, 2] := by
  have ha : |(!₂[-1 / 2, 1] : Plane) 0| ≤ 1 := by
    change |(-1 / 2 : ℝ)| ≤ 1
    norm_num
  rw [((decoupledCubicFlow_unique !₂[-1 / 2, 1]).2.2.2 ha).2 z hz h]
  have hd : Real.exp (-2 * -Real.log 2) = 4 := by
    rw [show -2 * -Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add,
      Real.exp_log (by norm_num)]
    norm_num
  change !₂[(-1 / 2) / Real.sqrt ((-1 / 2) ^ 2 + (1 - (-1 / 2) ^ 2) *
    Real.exp (-2 * -Real.log 2)), 1 * Real.exp (- -Real.log 2)] = _
  rw [hd, neg_neg, Real.exp_log (by norm_num),
    show (-1 / 2 : ℝ) ^ 2 + (1 - (-1 / 2) ^ 2) * 4 = 13 / 2 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num), div_div_eq_mul_div]
  norm_num

-- Both boundary lines support solutions for all real times, including nonzero ordinates.
example (a b : ℝ) (ha : |a| = 1) :
    IsIntegralCurve (fun t => !₂[a, b * Real.exp (-t)])
      (fun _ q => !₂[q 0 * (1 - q 0 ^ 2), -q 1] : ℝ → Plane → Plane) := by
  have ha₂ : a ^ 2 = 1 := by rw [← sq_abs, ha, one_pow]
  have heq : (fun t => decoupledCubicFlow t !₂[a, b]) = fun t => !₂[a, b * Real.exp (-t)] := by
    funext t
    change !₂[a / Real.sqrt (a ^ 2 + (1 - a ^ 2) * Real.exp (-2 * t)), b * Real.exp (-t)] = _
    simp [ha₂]
  rw [← heq]
  exact ((decoupledCubicFlow_unique !₂[a, b]).2.2.2 ha.le).1

end MathlibExtTest.Dynamics.DecoupledCubicFlow
