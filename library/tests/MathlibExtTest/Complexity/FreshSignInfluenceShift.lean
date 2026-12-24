/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FreshSignInfluenceShift
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (g : BoolCube n → ℝ) (r : ℝ) (S : Finset (Fin n)) :
    (𝔼 z : Bool, 𝔼 x, cubeVal z * g x * 1 * cubeChi n S x) = 0 :=
  ((fresh_sign_influence_shift g r).1 S).1
