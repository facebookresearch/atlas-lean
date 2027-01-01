/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.HingedBeamSpatialProfile
import Mathlib.Tactic.NormNum

/-! Importer checks for the value and the second derivative of the fourth-order spatial profile at
the origin. -/

open Mechanics.HingedBeam Real

-- The pure cosine profile `cos (2 x)` (`ω = 2`, `A = B = C = 0`, `D = 1`) has second derivative
-- `-4` at the origin.
example : ∃ X' : ℝ → ℝ,
    (∀ x, HasFDerivAt (fun x : ℝ => cos (2 * x)) (ContinuousLinearMap.toSpanSingleton ℝ (X' x)) x) ∧
      HasFDerivAt X' (ContinuousLinearMap.toSpanSingleton ℝ (-4)) 0 := by
  have h := (fourthOrderProfile_zero_of_pos (ω := 2) two_pos 0 0 0 1
    (X := fun x => cos (2 * x)) (fun x => by simp)).2
  norm_num at h
  exact h

-- The general lemma also covers `ω = 0`, which the source excludes: the profile is the constant
-- `A + B + D`, whose second derivative vanishes.
example (A B C D : ℝ) : ∃ X' : ℝ → ℝ,
    (∀ x, HasFDerivAt (fun _ : ℝ => A + B + D) (ContinuousLinearMap.toSpanSingleton ℝ (X' x)) x) ∧
      HasFDerivAt X' (ContinuousLinearMap.toSpanSingleton ℝ 0) 0 := by
  have h := (fourthOrderProfile_zero 0 A B C D (X := fun _ => A + B + D) (fun x => by simp)).2
  simpa using h
