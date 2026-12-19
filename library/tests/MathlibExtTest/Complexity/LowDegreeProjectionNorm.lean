/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LowDegreeProjectionNorm
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 4 → ℝ) := (low_degree_projection_norm f 2 (3/2) (by norm_num)).2 (by norm_num)

example (f : BoolCube 4 → ℝ) := (low_degree_projection_norm f 2 5 (by norm_num)).1 (by norm_num)
