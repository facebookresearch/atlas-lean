/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.GibonacciFibonacciFactorIdentity

/-! # Tests for the gibonacci identity with Fibonacci-square denominators -/

open MetaMathlibExt

local notation "F" => fun n : ℤ => (Int.fib n : ℝ)

-- At r = 2 and k = -1, the two sides are 3/2 - 1 and 3/2 - 2/2.
example : F (2 + 2) / (F (2 * (-1)) ^ 2 + 1) - F 2 / (F (2 * (-1) + 2) ^ 2 + 1) =
    (F (2 * (-1) + 2 + 3) + F (2 * (-1) + 2 + 1)) /
      (F (2 * (-1) + 1) * (F (2 * (-1) + 1) ^ 2 + 1)) - F (2 + 1) / (F (2 * (-1) + 1) ^ 2 + 1) := by
  norm_num [show Int.fib (-2) = -1 by decide, show Int.fib 3 = 2 by decide,
    show Int.fib 4 = 3 by decide]

example : F (2 + 2) / (F (2 * (-1)) ^ 2 + 1) - F 2 / (F (2 * (-1) + 2) ^ 2 + 1) =
    (F (2 * (-1) + 2 + 3) + F (2 * (-1) + 2 + 1)) /
      (F (2 * (-1) + 1) * (F (2 * (-1) + 1) ^ 2 + 1)) - F (2 + 1) / (F (2 * (-1) + 1) ^ 2 + 1) := by
  exact gibonacci_div_fib_sq_add_one_identity F
    (fun j => by
      simpa only [Int.cast_add, add_comm] using
        congrArg (fun x : ℤ => (x : ℝ)) (Int.fib_add_two j))
    2 (-1)
