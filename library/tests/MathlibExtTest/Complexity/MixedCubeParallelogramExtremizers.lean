/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MixedCubeParallelogramExtremizers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f g h k : BoolCube n → ℝ)
    (dis : ∀ S, boolFourierCoeff n f S = 0 ∨ boolFourierCoeff n g S = 0) :
    (𝔼 x, 𝔼 y, 𝔼 z, f x * g y * h z * k (cubeMul (cubeMul x y) z)) = 0 := by
  have e := (mixed_cube_parallelogram_extremizers f g h k).1
  apply e.trans; apply sum_eq_zero; intro S _; rcases dis S with s|s <;> simp [s]
