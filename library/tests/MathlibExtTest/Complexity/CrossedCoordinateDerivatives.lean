/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CrossedCoordinateDerivatives
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f g : BoolCube 2 → ℝ) := crossed_coordinate_derivatives f g (i := 0) (j := 1) (by decide)
