/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OrderedThresholdInfluences
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (t : ℝ) (a : Fin 3 → ℝ) (order : |a 1| ≤ |a 0|) :=
  ordered_threshold_influences a t 0 1 order
