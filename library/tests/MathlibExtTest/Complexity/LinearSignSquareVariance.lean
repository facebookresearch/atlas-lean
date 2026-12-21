/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LinearSignSquareVariance
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (a : Fin 3 → ℝ) := (linear_sign_square_variance (by decide : 0 < 3) a).2.2.2
