/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NearestFlatWalshRounding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (t : ℝ) (ht : 0 < t) :
    ∃ g : BoolCube n → ℝ, (∀ S, |boolFourierCoeff n g S|=t) ∧ ∀ h : BoolCube n → ℝ,
      (∀ S, |boolFourierCoeff n h S|=t) → (𝔼 x,(f x-g x)^2) ≤ 𝔼 x,(f x-h x)^2 := by
  have least := (nearest_flat_walsh_rounding f t ht).1
  obtain ⟨g,hg,att⟩ := least.1
  exact ⟨g,hg,fun h hh => att.le.trans (least.2 ⟨h,hh,rfl⟩)⟩
