/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.LorenzKrishnamurthy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-!
# Checks for the Lorenz–Krishnamurthy model

A nonconstant fast oscillation tests the time scale and both fast signs.

## i. Overview

With $b=3/4$ and $R=5/6$ the scale is $1/2$. Setting the slow amplitudes to zero leaves
a circular motion at angular frequency two.

## ii. Key results

The tests also check the slow feedback terms and exclude zero parameter values.

## iii. Table of contents

- A. Oscillation and feedback
- B. Parameter boundaries

## iv. References

- `PhyslibExt.EarthScience.LorenzKrishnamurthy`
-/

open EarthScience.LorenzKrishnamurthy

/-! ## A. Oscillation and feedback -/

/-- The fast pair can move even with zero slow amplitudes. -/
example : IsMotion (3 / 4) (5 / 6) 0 0 0 (fun t => Real.cos (2 * t))
    (fun t => Real.sin (2 * t)) := by
  have hs : Real.sqrt (1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have he : 3 / 4 * (5 / 6) / Real.sqrt (1 + (3 / 4 : ℝ) ^ 2) = (2 : ℝ)⁻¹ := by
    rw [hs]
    norm_num
  refine ⟨by norm_num, by norm_num, fun t => ?_⟩
  have ht : HasDerivAt (fun z : ℝ => 2 * z) 2 t := hasDerivAt_const_mul 2
  rw [he]
  simpa using And.intro ht.cos ht.sin

/-- Both feedback terms contain the fast variable $y$, with opposite signs. -/
example {b R : ℝ} {u v w x y : ℝ → ℝ} (h : IsMotion b R u v w x y) (t : ℝ) :
    let ε := b * R / Real.sqrt (1 + b ^ 2)
    deriv u t = -v t * w t + ε * b * v t * y t ∧
      deriv v t = u t * w t - ε * b * u t * y t := by
  obtain ⟨_, _, _, _, _, hu, hv, _⟩ := ((isMotion_iff b R u v w x y).mp h).2.2 t
  exact ⟨hu, hv⟩

/-! ## B. Parameter boundaries -/

/-- Neither parameter may be zero, even in the stationary zero state. -/
example : ¬IsMotion 1 0 0 0 0 0 0 ∧ ¬IsMotion 0 1 0 0 0 0 0 := by
  exact ⟨fun h => (lt_irrefl _) h.2.1, fun h => (lt_irrefl _) h.1⟩
