/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Int.Fib.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.GelinCesaroAlternatingSum

namespace MathlibExtTest.NumberTheory.Recurrences.GelinCesaroTwoSequence

open MetaMathlibExt

private def fibShift (s j : ℤ) : ℝ := Int.fib (j + s)

private theorem fibShift_step (s j : ℤ) :
    fibShift s (j + 2) = fibShift s (j + 1) + fibShift s j := by
  simp only [fibShift]
  rw [show j + 2 + s = j + s + 2 by omega, show j + 1 + s = j + s + 1 by omega,
    Int.fib_add_two, Int.cast_add, add_comm]

private abbrev G := fibShift 1
private abbrev H := fibShift 2

private theorem fib_three : Nat.fib 3 = 2 := by decide
private theorem fib_four : Nat.fib 4 = 3 := by decide
private theorem fib_five : Nat.fib 5 = 5 := by decide
private theorem fib_six : Nat.fib 6 = 8 := by decide
private theorem fib_seven : Nat.fib 7 = 13 := by decide
private theorem fib_eight : Nat.fib 8 = 21 := by decide

-- At k = 3 and r = 1, all four products and both seed corrections are nonzero.
private theorem left_value :
    H 2 * G 2 * G 4 * G 5 + G 1 * H 3 * G 4 * G 5 +
      G 1 * G 2 * H 5 * G 5 + G 1 * G 2 * G 4 * H 6 = 858 := by
  norm_num [G, H, fibShift, Int.fib, fib_three, fib_four, fib_five, fib_six, fib_seven, fib_eight]

example : 4 * H 4 * G 3 ^ 3 - 2 * (G 0 ^ 2 - G 1 ^ 2 + G 0 * G 1) * G 0 * (H 3 + H 1) +
    2 * (G 0 ^ 2 - G 1 ^ 2 + G 0 * G 1) * G 1 * (H 2 + H 0) = 858 := by
  norm_num [G, H, fibShift, Int.fib, fib_three, fib_four, fib_five, fib_six, fib_seven, fib_eight]

-- A client obtains the value of the seed-corrected expression from the four products.
example : 4 * H 4 * G 3 ^ 3 - 2 * (G 0 ^ 2 - G 1 ^ 2 + G 0 * G 1) * G 0 * (H 3 + H 1) +
    2 * (G 0 ^ 2 - G 1 ^ 2 + G 0 * G 1) * G 1 * (H 2 + H 0) = 858 :=
  (gibonacci_gelin_cesaro_two_sequence G H (fibShift_step 1) (fibShift_step 2) 3 1).symm.trans
    left_value

end MathlibExtTest.NumberTheory.Recurrences.GelinCesaroTwoSequence
