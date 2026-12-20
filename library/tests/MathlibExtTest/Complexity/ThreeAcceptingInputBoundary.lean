/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeAcceptingInputBoundary
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (three_accepting_input_boundary 3).1 (by decide)
example := (three_accepting_input_boundary 2).2.1 rfl
