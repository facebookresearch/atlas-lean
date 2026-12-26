/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.SphericalThermal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A spherical thermal released at zero volume

Check the ascent at half time and at the first turning point using a nested square root.

## i. Overview

Let `r(t) = √√(1 - cos t)`. Take volume `r³`, momentum `sin`, total buoyancy `cos` and
height `4r`. The radius is continuous at release. Its derivative is used only for
`0 < t < π`, where both square roots have positive arguments and the volume is positive.

## ii. Key results

The example checks the initial data and all four differential equations, then obtains
height `4` at `π/2` and `4 * 2^(1/4)` at `π` from the ascent theorem.

## iii. Table of contents

- A. A solution on the closed ascent interval

## iv. References

- `PhyslibExt.EarthScience.SphericalThermal`
-/

open EarthScience Real

/-! ## A. A solution on the closed ascent interval -/

example :
    let r : ℝ → ℝ := fun t => √(√(1 - cos t))
    let z : ℝ → ℝ := fun t => 4 * r t
    z (π / 2) = 4 ∧ z π = 4 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
  intro r z
  let v : ℝ → ℝ := fun t => r t ^ 3
  have hr : Continuous r := (continuous_const.sub continuous_cos).sqrt.sqrt
  have hd (t : ℝ) : HasDerivAt (fun s => 1 - cos s) (sin t) t := by
    simpa using (hasDerivAt_cos t).const_sub 1
  have hpos (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) π) : 0 < 1 - cos t := by
    apply sub_pos.mpr
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
  have hsq (t : ℝ) : r t ^ 2 = √(1 - cos t) := sq_sqrt (sqrt_nonneg _)
  have hrd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) π) :
      HasDerivAt r (sin t / (4 * r t ^ 3)) t := by
    have h := hpos t ht
    refine (((hd t).sqrt h.ne').sqrt (sqrt_pos.mpr h).ne').congr_deriv ?_
    change sin t / (2 * √(1 - cos t)) / (2 * r t) = _
    rw [div_div, ← hsq t]
    ring
  have hdv (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) π) :
      HasDerivAt v (3 * r t ^ 2 * (sin t / (4 * r t ^ 3))) t := by
    refine ((hrd t ht).pow 3).congr_deriv ?_
    norm_num
  have hp (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) π) : 0 < v t :=
    pow_pos (sqrt_pos.mpr (sqrt_pos.mpr (hpos t ht))) _
  have hvpow : (fun t => v t ^ (4 / 3 : ℝ)) = fun t => 1 - cos t := by
    funext t
    have hrt : 0 ≤ r t := sqrt_nonneg _
    dsimp [v]
    rw [← Real.rpow_natCast (r t) 3, ← Real.rpow_mul hrt,
      show (↑(3 : ℕ) : ℝ) * (4 / 3) = 4 by norm_num, Real.rpow_ofNat,
      show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq, sq_sqrt (sub_nonneg.mpr (cos_le_one t))]
  have hdV (t : ℝ) : HasDerivAt (fun s => v s ^ (4 / 3 : ℝ)) (sin t) t := by
    rw [hvpow]
    exact hd t
  have hdz (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) π) : HasDerivAt z (sin t / v t) t := by
    refine ((hrd t ht).const_mul 4).congr_deriv ?_
    rw [← div_div]
    dsimp [v]
    ring
  have height (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) π) :
      z t = 4 * (1 - cos t) ^ (1 / 4 : ℝ) :=
    sphericalThermal_height (v := v) (m := sin) (f := cos) (z := z)
      (hr.pow 3).continuousOn continuous_sin.continuousOn continuous_cos.continuousOn
      (hr.const_mul 4).continuousOn
      (fun s hs => (hdv s hs).differentiableAt.differentiableWithinAt)
      hp (by simp [v, r]) sin_zero cos_zero (by simp [z, r]) (fun s _ => hdV s)
      (fun t _ => hasDerivAt_sin t) (fun t _ => hasDerivAt_cos t) hdz ht
  constructor
  · rw [height (π / 2) ⟨(half_pos pi_pos).le, half_le_self pi_pos.le⟩]
    simp
  · rw [height π ⟨pi_pos.le, le_rfl⟩, cos_pi]
    norm_num
