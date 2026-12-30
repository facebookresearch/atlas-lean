/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Variational.AccelerationAction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Tests for the scalar acceleration action
-/

open MathlibExt.Analysis.Variational Set

-- A unit running cost accumulates over the interval; the terminal position is added once.
example {a b : ℝ} (hab : a < b) :
    scalarAccelerationAction a b (fun _ _ _ _ => 1) (fun z _ => z) id hab
      contDiff_const contDiff_fst contDiff_id.contDiffOn = (b - a) + b := by
  simp [scalarAccelerationAction, intervalIntegral.integral_const]

-- A parabola continued by a constant after b has acceleration 2 on the interval and
-- terminal velocity 2b from the left, even when the ambient derivative does not exist.
example {a b : ℝ} (hab : a < b) :
    scalarAccelerationAction a b (fun _ _ acc _ => acc) (fun _ v => v)
      (fun t => min t b * min t b) hab contDiff_snd.snd.fst contDiff_snd
      ((contDiff_id.mul contDiff_id).contDiffOn.congr fun _ ht => by rw [min_eq_left ht.2]; rfl) =
      (b - a) * 2 + (b + b) := by
  have hq : EqOn (fun t => min t b * min t b) (fun t => t * t) (Icc a b) := by
    intro t ht
    simp only [min_eq_left ht.2]
  have hv : EqOn (derivWithin (fun t => min t b * min t b) (Icc a b))
      (fun t => t + t) (Icc a b) := by
    intro t ht
    rw [derivWithin_congr hq (hq ht)]
    have hd := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab t ht)
    simpa only [one_mul, mul_one] using! hd
  have ha : EqOn (derivWithin (derivWithin (fun t => min t b * min t b) (Icc a b)) (Icc a b))
      (fun _ => 2) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    intro t ht
    rw [derivWithin_congr hv (hv ht)]
    have hd := ((hasDerivAt_id' t).add (hasDerivAt_id' t)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab t ht)
    simpa only [one_add_one_eq_two] using! hd
  unfold scalarAccelerationAction
  dsimp only
  rw [intervalIntegral.integral_congr ha, intervalIntegral.integral_const, smul_eq_mul,
    hv (right_mem_Icc.mpr hab.le)]
