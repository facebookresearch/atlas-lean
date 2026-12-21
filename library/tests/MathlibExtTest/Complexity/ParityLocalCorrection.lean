/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityLocalCorrection
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

-- Exact agreement with a parity gives zero correction error at every requested point.
example {n : ℕ} (f : BoolCube n → Bool) (S : Finset (Fin n))
    (h : boolDist (fun y => cubeVal (f y)) (cubeChi n S) = 0) (x : BoolCube n) :
    (𝔼 y, if cubeVal (f y) * cubeVal (f (cubeMul y x)) ≠ cubeChi n S x then (1 : ℝ) else 0) = 0 :=
  le_antisymm (by simpa using localCorrection_error_le f S h.le x)
    (expect_nonneg fun _ _ => by split <;> norm_num)
