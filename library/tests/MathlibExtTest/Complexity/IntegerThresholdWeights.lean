/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IntegerThresholdWeights

open BooleanCube Finset
open scoped BigOperators

-- On the constant frequency alone, the replacement still uses just an integer offset.
example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (b : ℝ)
    (sep : ∀ x, 0 < f x * b) : ∃ z : ℤ, ∀ x, 0 < f x * z := by
  obtain ⟨z,h⟩ := integer_threshold_weights f hf {∅} (fun _ => b) (by simpa using sep)
  exact ⟨z ∅,by simpa using h⟩
