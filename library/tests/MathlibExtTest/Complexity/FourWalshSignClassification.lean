/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourWalshSignClassification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open scoped symmDiff

example {n : ℕ} (A B C D : Finset (Fin n))
    (dis : A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D) :
    ¬ ∀ x : BoolCube n,
      let v := (1/2)*cubeChi n A x + (1/2)*cubeChi n B x +
        (1/2)*cubeChi n C x + (1/2)*cubeChi n D x
      v = 1 ∨ v = -1 := by
  intro h
  have eq := (four_walsh_sign_classification A B C D (1/2) (1/2) (1/2) (1/2) dis
    (by norm_num)).mp h
  norm_num at eq
