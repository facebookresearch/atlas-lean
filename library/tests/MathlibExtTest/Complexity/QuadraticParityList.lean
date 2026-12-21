/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QuadraticParityList
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (sign : ∀ x, f x=1 ∨ f x= -1)
    (deriv : ∀ y, ∃ (b : Bool) (T : Finset (Fin n)), ∀ x,
      f x*f (cubeMul x y) = cubeVal b*cubeChi n T x) :
    (univ.filter fun S => boolFourierCoeff n f S ≠ 0).card ∣ 2^n := by
  obtain ⟨_,count⟩ := quadratic_parity_list f sign deriv
  exact ⟨_,count.symm⟩
