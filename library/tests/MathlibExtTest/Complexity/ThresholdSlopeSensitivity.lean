/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThresholdSlopeSensitivity
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (p f : BoolCube 2 → ℝ) (sg : ∀ x, f x=1 ∨ f x= -1) (sep : ∀ x, 0 < f x*p x)
    (incr : ∀ i x, 0 ≤ cubeVal (x i)*(p x-p (flipCoord x i))) : boolTotalInfluence f^2 ≤ 2 := by
  have h := threshold_slope_sensitivity p f (fun _ _ => 1) sg sep (by simp) (by simp)
    (by simpa using incr)
  simpa [boolTotalInfluence,boolInfluence] using h
