/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoiseSensitivitySlopeFromTail
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 4 → ℝ) (h : ∀ x, |f x| = 1) :=
  noise_sensitivity_slope_from_tail f h 2 (by norm_num) (d := 1/4)
