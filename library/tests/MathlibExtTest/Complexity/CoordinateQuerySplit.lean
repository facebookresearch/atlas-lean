/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CoordinateQuerySplit
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → ℝ) :
    (𝔼 x, f x * (f x - (f (Function.update x 1 true) + f (Function.update x 1 false)) / 2)) =
      boolInfluence f 1 := (coordinate_query_split f 1).2.2.1
