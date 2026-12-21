/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LowDegreeScoreTail
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 6 → ℝ) (h : MultilinearDegreeLE 6 f 2) (t : ℝ)
    (ht : Real.sqrt (2 * Real.exp 1) ^ 2 ≤ t) :=
  (low_degree_score_tail (by decide : 0 < 2) f h t ht).1
