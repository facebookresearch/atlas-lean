/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OptimalCoordinateJunta
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (balanced : (𝔼 x, f x) = 0) : 2*boolDist f (fun _ => 1) = 1 := by
  have e := (optimal_coordinate_junta f hf ∅).2.2.1
  simpa [balanced] using e
