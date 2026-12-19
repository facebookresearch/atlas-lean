/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoisyNormInterpolation
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → ℝ) := noisy_norm_interpolation f (q := 2) (by norm_num)
  ⟨1, by norm_num, by norm_num⟩ ⟨0, by norm_num, by norm_num⟩ (by norm_num)
