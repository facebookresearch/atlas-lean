/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SignedTranslationConstraintOptimum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (w : BoolCube n → ℝ) (s : BoolCube n → Bool) (hw : ∀ x, 0 ≤ w x)
    (f : BoolCube n → ℝ) (sign : ∀ x, f x=1 ∨ f x= -1) :
    ∃ T : Finset (Fin n), (∑ z,if cubeChi n T z=cubeVal (s z) then 0 else w z)≤
      ∑ z,w z*(𝔼 x,if f (cubeMul x z)=cubeVal (s z)*f x then (0:ℝ) else 1) := by
  obtain ⟨T,_,_,least,_,_,_⟩ := signed_translation_constraint_optimum w s hw
  exact ⟨T,least.2 ⟨f,sign,rfl⟩⟩
