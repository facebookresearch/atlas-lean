/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SingleFrequencySignCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example : (Set.range (fun (k : Bool × Finset (Fin 3)) (x : BoolCube 3) =>
    cubeVal k.1*cubeChi 3 k.2 x)).ncard=16 := by
  simpa using (single_frequency_sign_count 3).2.2
