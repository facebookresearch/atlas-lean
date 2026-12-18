/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThresholdScoreTail
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (a : Fin 4 → ℝ) (unit : ∑ i, a i^2=1) :=
  threshold_score_tail a unit 2 (by norm_num)
