/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.Acoustics.TaylorShockProfile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Taylor shock profiles

Check the scale and orientation of a shifted profile and the symmetry of arbitrary solutions.

## i. Overview

At `T = 32` the height is `1/2`. For general `T > 8`, a `C²` profile strictly between zero
and the height, satisfying the profile equation and both end conditions, has a centre of
point symmetry at half height.

## ii. Key results

- A profile centred at `-3` satisfies the equation with speed `1/4` and has the prescribed limits.
- The values at equal offsets on opposite sides of a centre sum to the height.

## iii. Table of contents

- A. The two directions of the classification

## iv. References

- `Acoustics.taylor_shock_profile_iff`
-/

open Acoustics Filter
open scoped Topology

/-! ## A. The two directions of the classification -/

example :
    let W := fun X : ℝ => 1 / 4 * (1 - Real.tanh ((X + 3) / 8))
    (∀ X, deriv (deriv W) X + (1 / 4 - W X) * deriv W X = 0) ∧
      Tendsto W atBot (𝓝 (1 / 2)) ∧ Tendsto W atTop (𝓝 0) := by
  intro W
  have hh : Real.sqrt (8 / 32) = 1 / 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hf := taylor_shock_profile_iff (T := 32) (by norm_num) W
  dsimp only at hf
  rw [hh, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hf
  refine (hf.mpr ⟨-3, ?_⟩).2.2
  funext X
  simp only [W, sub_neg_eq_add, show 1 / 2 * (X + 3) / 4 = (X + 3) / 8 by ring]

example {T : ℝ} (hT : 8 < T) (W : ℝ → ℝ) :
    let h := Real.sqrt (8 / T)
    ContDiff ℝ 2 W → (∀ X, 0 < W X ∧ W X < h) →
    (∀ X, deriv (deriv W) X + (h / 2 - W X) * deriv W X = 0) →
    Tendsto W atBot (𝓝 h) → Tendsto W atTop (𝓝 0) →
    ∃ A, ∀ X : ℝ, W (A + X) + W (A - X) = h := by
  intro h hW hrange hode hleft hright
  obtain ⟨A, rfl⟩ := (taylor_shock_profile_iff hT W).mp ⟨hW, hrange, hode, hleft, hright⟩
  refine ⟨A, fun X => ?_⟩
  simp only [add_sub_cancel_left, show A - X - A = -X by ring, mul_neg, neg_div, Real.tanh_neg]
  dsimp [h]
  ring
