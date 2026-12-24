/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParitySupportDifferences
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

open scoped symmDiff

example {n : ℕ} (f : BoolCube n → ℝ) (sg : ∀ x, f x=1 ∨ f x= -1) :
    (univ.filter fun S => boolFourierCoeff n f S ≠ 0).card ≠ 2 := by
  intro two
  let F := univ.filter fun S => boolFourierCoeff n f S ≠ 0
  obtain ⟨S,T,ne,eq⟩ := card_eq_two.mp two
  obtain ⟨U,hU,_,_,us,ut,_⟩ := parity_support_differences f sg S (by simp [eq]) T (by simp [eq]) ne
  simp [eq,us,ut] at hU
