/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeFlipEntropyDissipation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real

example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, 0 < f x) (i : Fin n) (x : BoolCube n)
    (ne : f (flipCoord x i) ≠ f x) :
    0 < (∑ j : Fin n, (1:ℝ)*(𝔼 y, (f y-f (flipCoord y j))*(log (f y)-log (f (flipCoord y j)))))/2 := by
  have h := cube_flip_entropy_dissipation f hf (fun _ => 1) (fun _ => zero_le_one)
  refine lt_of_le_of_ne h.2.1 fun eq => ne (h.2.2.mp eq.symm i zero_lt_one x)
