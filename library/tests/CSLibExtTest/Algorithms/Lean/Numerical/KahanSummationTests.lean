/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.KahanSummation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Floor

/-!
# Kahan compensated summation tests

* One summand: the computed sum is the summand; the empty list gives `(0, 0)`.
* The first entry starts the running sum unrounded: `fl 2 5 = 4`, but the running sum after `5`
  is `5`.
* Over `ℚ` with `p = 2` significand bits, the floating-point summands `1, 1/4, 1/4` sum exactly
  to `3/2`. Adding them left to right with a rounding after each addition gives `1`: `5/4` is a
  tie between `1` and `3/2` and rounds to `1`, whose significand `2` (at exponent `-1`) is even.
  Kahan's compensated summation keeps the lost `1/4` in the correction `c₂ = -1/4`, then adds
  `y₃ = fl (1/4 - (-1/4)) = 1/2`, and computes `3/2`.

Closed checks evaluate `fl` with `decide +kernel`.
-/

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.Numerical.KahanSummationTests

open Cslib.Algorithms.Lean.FloatingPoint Cslib.Algorithms.Lean.Numerical.Summation

/-! One summand, and the empty list -/

example (p : ℕ) (hp : 1 ≤ p) (x : ℚ) (hx : IsFloat p x) :
    kahanSum p hp [x] (List.cons_ne_nil x []) (by simpa using hx) = x :=
  rfl

example (p : ℕ) (x : ℝ) : kahanState p [x] = (x, 0) :=
  kahanState_singleton p x

example (p : ℕ) : kahanState p ([] : List ℚ) = (0, 0) :=
  rfl

/-! The first entry is not rounded -/

example : fl 2 (5 : ℚ) = 4 := by decide +kernel

example : kahanState 2 [(5 : ℚ)] = (5, 0) :=
  rfl

/-! A worked example at `p = 2` in which compensation changes the computed sum -/

/-- `1` is a `p = 2` float. -/
theorem isFloat_two_one : IsFloat 2 (1 : ℚ) :=
  ⟨1, 0, by norm_num, by norm_num⟩

/-- `1/4` is a `p = 2` float. -/
theorem isFloat_two_quarter : IsFloat 2 (1 / 4 : ℚ) :=
  ⟨1, -2, by norm_num, by norm_num⟩

/-- `3/2` is a `p = 2` float. -/
theorem isFloat_two_three_halves : IsFloat 2 (3 / 2 : ℚ) :=
  ⟨3, -1, by norm_num, by norm_num⟩

/-- `5/4` is not a `p = 2` float: it lies strictly between the neighbours `1` and `3/2`. -/
example : fl 2 ((1 : ℚ) + 1 / 4) = 1 := by decide +kernel

/-- The uncompensated sum, left to right with a rounding after each addition, is `1`. -/
example : fl 2 (fl 2 ((1 : ℚ) + 1 / 4) + 1 / 4) = 1 := by decide +kernel

/-- After two summands, the running sum is `1` and the correction is `-1/4`. -/
example : kahanState 2 [(1 : ℚ), 1 / 4] = (1, -1 / 4) := by decide +kernel

/-- After three summands, the running sum is the exact sum `3/2` and the correction is `0`. -/
theorem kahanState_example : kahanState 2 [(1 : ℚ), 1 / 4, 1 / 4] = (3 / 2, 0) := by
  decide +kernel

/-- The three summands are `p = 2` floats. -/
theorem isFloat_example : ∀ x ∈ [(1 : ℚ), 1 / 4, 1 / 4], IsFloat 2 x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact isFloat_two_one
  · exact isFloat_two_quarter
  · exact isFloat_two_quarter

/-- Kahan's compensated summation of `1, 1/4, 1/4` at `p = 2` computes the exact sum `3/2`. -/
example :
    kahanSum 2 (by norm_num) [(1 : ℚ), 1 / 4, 1 / 4] (List.cons_ne_nil _ _) isFloat_example =
      1 + 1 / 4 + 1 / 4 := by
  rw [kahanSum, kahanState_example]
  norm_num

/-- The computed sum differs from the uncompensated one. -/
example :
    kahanSum 2 (by norm_num) [(1 : ℚ), 1 / 4, 1 / 4] (List.cons_ne_nil _ _) isFloat_example ≠
      fl 2 (fl 2 ((1 : ℚ) + 1 / 4) + 1 / 4) := by
  rw [kahanSum, kahanState_example]
  decide +kernel

/-- The step lemma reproduces the last step of the example from the state after two summands. -/
example :
    kahanState 2 ([(1 : ℚ), 1 / 4] ++ [1 / 4]) =
      (fl 2 (1 + fl 2 (1 / 4 - -1 / 4)),
        fl 2 (fl 2 (fl 2 (1 + fl 2 (1 / 4 - -1 / 4)) - 1) - fl 2 (1 / 4 - -1 / 4))) :=
  kahanState_append_singleton 2 (List.cons_ne_nil _ _) (by decide +kernel) (1 / 4)

/-- The intermediate values of the last step: `y₃ = 1/2`, `s₃ = 3/2`, `c₃ = 0`. -/
example :
    fl 2 ((1 : ℚ) / 4 - -1 / 4) = 1 / 2 ∧ fl 2 ((1 : ℚ) + 1 / 2) = 3 / 2 ∧
      fl 2 (fl 2 ((3 : ℚ) / 2 - 1) - 1 / 2) = 0 := by
  decide +kernel

/-! Over the reals, at 53 bits -/

example (xs : List ℝ) (hxs : xs ≠ []) (hfl : ∀ x ∈ xs, IsFloat 53 x) :
    kahanSum 53 (by norm_num) xs hxs hfl = (kahanState 53 xs).1 :=
  rfl

end CSLibExtTest.Algorithms.Lean.Numerical.KahanSummationTests
