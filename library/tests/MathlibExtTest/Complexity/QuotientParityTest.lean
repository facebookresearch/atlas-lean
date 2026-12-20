/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QuotientParityTest
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {G : Type*} [Group G] [Fintype G] (θ : G → BoolCube n)
    (hθ : ∀ a b, θ (a * b) = cubeMul (θ a) (θ b)) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (pass : (3/4 : ℝ) ≤ 𝔼 r, 𝔼 x, 𝔼 y, if f x * f y = f (cubeMul (cubeMul x y) (θ r))
      then (1:ℝ) else 0) :
    ∃ S, (∀ r, cubeChi n S (θ r) = 1) ∧ boolDist f (cubeChi n S) ≤ 1/4 := by
  apply (quotient_parity_test θ hθ).2 f hf (1/4) (by norm_num)
  rw [show (1:ℝ) - 1/4 = 3/4 by norm_num]
  exact pass
