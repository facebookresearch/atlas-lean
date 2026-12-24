/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConstantSensitivityWalshLevel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x=1 ∨ f x= -1) (k : ℕ)
    (x : BoolCube n) (ne : (univ.filter fun i => f (flipCoord x i)≠f x).card≠k) :
    ¬ ∀ S : Finset (Fin n), S.card≠k → boolFourierCoeff n f S=0 := by
  intro h; exact ne ((constant_sensitivity_walsh_level f hf k).2.2.mpr h x)
