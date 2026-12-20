/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WeakParityForThresholds
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p f : BoolCube n → ℝ) (deg : MultilinearDegreeLE n p 1)
    (pos : 0 < 𝔼 x, p x ^ 2) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (align : ∀ x, p x ≠ 0 → (f x = 1 ↔ 0 < p x)) :
    1 ≤ 9 * ∑ S ∈ univ.filter (fun S => boolFourierCoeff n p S ≠ 0),
        boolFourierCoeff n f S ^ 2 := by simpa using (threshold_weak_parity p f deg pos sg align).1
