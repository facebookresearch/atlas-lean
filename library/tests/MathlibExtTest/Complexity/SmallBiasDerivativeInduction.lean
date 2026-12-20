/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmallBiasDerivativeInduction
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (Z : A → BoolCube n) (Y : B → BoolCube n) (f : BoolCube n → ℝ) (sg : ∀ x, f x=1 ∨ f x= -1)
    (bias : ∀ S : Finset (Fin n), S.Nonempty → |𝔼 b,cubeChi n S (Y b)| ≤ 0)
    (eq : ∀ u v,(𝔼 a,f (cubeMul (Z a) u)*f (cubeMul (Z a) v)) =
      𝔼 x,f (cubeMul x u)*f (cubeMul x v)) :
    (𝔼 a,𝔼 b,f (cubeMul (Z a) (Y b))) = 𝔼 x,f x := by
  have h := small_bias_derivative_induction Z Y f sg 0 0 (by norm_num) (by norm_num) bias
    (fun u v => by rw [eq]; norm_num)
  apply sub_eq_zero.mp
  simpa using h
