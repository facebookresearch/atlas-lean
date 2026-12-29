/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomRectangleAdditiveRisk
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (f : I → J → ℝ)
    (u : I → ℝ) (v : J → ℝ) :
    (𝔼 x,𝔼 x',𝔼 y,𝔼 y',(f x y-f x' y-f x y'+f x' y')^2) ≤
      4*(𝔼 x,𝔼 y,(f x y-(u x+v y))^2) := by
  have h := random_rectangle_additive_risk f
  rw [h.1]; exact mul_le_mul_of_nonneg_left (h.2.2.2 ⟨u,v,rfl⟩) (by norm_num)
