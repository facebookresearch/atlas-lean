/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StableInfluencePower
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1) :=
  stable_influence_power f sg 0 (1/2) (by constructor <;> norm_num)
