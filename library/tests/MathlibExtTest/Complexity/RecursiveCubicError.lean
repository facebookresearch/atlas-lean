/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RecursiveCubicError
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example : ∃ D : (n : ℕ) → (BoolCube n → ℝ) → ℝ, D 0 (fun _ => 3) = 0 ∧
    D 1 (fun x => cubeVal (x 0)) = 1 := by
  obtain ⟨D, hz, _, _, hbit, _⟩ := recursive_cubic_error
  exact ⟨D, hz _, hbit⟩
