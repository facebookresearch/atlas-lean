/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshRevealDifference
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {f : BoolCube 4 → ℝ} := (walsh_reveal_difference f ∅ univ (empty_subset _)).2.2
