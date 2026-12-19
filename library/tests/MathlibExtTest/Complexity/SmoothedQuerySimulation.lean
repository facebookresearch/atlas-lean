/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmoothedQuerySimulation
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (x : Fin 2 → BoolCube 3) (P : BoolCube 2 → Bool) :=
  (smoothed_query_simulation x P ⟨1/2, by norm_num, by norm_num⟩).2 0
