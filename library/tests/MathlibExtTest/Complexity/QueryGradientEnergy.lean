/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QueryGradientEnergy
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 4 → ℝ) (hs : ∀ x, f x = 1 ∨ f x = -1) (x : BoolCube 4) :=
  (query_gradient_energy f).2 hs x
