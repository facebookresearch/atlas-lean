/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnknownNoiseInverseCenter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (y : BoolCube n → ℝ) (r : ℝ) (pos : 0<r) (le : r≤1)
    (g : BoolCube n → ℝ) (data : boolNoiseOp r g=y) :
    g=boolNoiseOp r⁻¹ y ∧ (𝔼 x,(boolNoiseOp r⁻¹ y x-g x)^2)=0 := by
  have exactFit := ((unknown_noise_inverse_center y r r pos le_rfl le).1 r ⟨le_rfl,le_rfl⟩).2 g
  obtain rfl := exactFit.mp data; simp
