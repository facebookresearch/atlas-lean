/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NearPerfectAffineBLR
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {R : Type} [Fintype R] [Nonempty R] (f : BoolCube n → ℝ)
    (sg : ∀ x, f x = 1 ∨ f x = -1) (y : R → BoolCube n)
    (b : ∀ S T : Finset (Fin n), S ≠ T → |𝔼 r, cubeChi n S (y r)*cubeChi n T (y r)| ≤ 1/4)
    (p : (𝔼 r, 𝔼 x, if f x*f (y r) = f (cubeMul (y r) x) then (1:ℝ) else 0) = 1) :
    ∃ S, 1 ≤ boolFourierCoeff n f S^2 := by
  have H := near_perfect_affine_blr f sg y (1/4) 1 (by norm_num) (by norm_num)
    (by apply Real.sqrt_le_iff.mpr; norm_num) b (by simpa using p)
  convert H using 2; norm_num
