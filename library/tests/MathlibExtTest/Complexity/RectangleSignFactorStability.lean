/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RectangleSignFactorStability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (g : I → ℝ) (h : J → ℝ) (sg : ∀ i, g i = 1 ∨ g i = -1) (sh : ∀ j, h j = 1 ∨ h j = -1) :
    let f := fun i j => g i * h j
    (𝔼 a, 𝔼 b, 𝔼 i, 𝔼 j, if f a b*f a j*f i b*f i j = -1 then (1:ℝ) else 0) = 0 := by
  intro f
  have sf i j : f i j = 1 ∨ f i j = -1 := by
    rcases sg i with p|p <;> rcases sh j with q|q <;> norm_num [f,p,q]
  exact (rectangle_sign_factor_stability f sf).2.2.mpr ⟨g,h,sg,sh,fun _ _ => rfl⟩
