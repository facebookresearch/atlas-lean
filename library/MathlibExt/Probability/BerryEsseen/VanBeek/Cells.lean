/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Basic

/-!
# Integer bounds on a rectangular grid

The rows are indexed by the lower hundredths `d` of the third
moment ratio from 10 through 69. The columns use the lower
hundredths `i` of the normalized frequency from 0 through 99.
Keep every bound in millionths and round up after integer division.
The first column uses only the Taylor estimate because the modulus
estimate would divide by the left endpoint zero.

The row sums are evaluated by the kernel. A recursive partial sum
and a Boolean test reduce the computation to natural number
arithmetic, with a separate proof relating the test to finite sums.
-/

@[expose] public section

namespace BerryEsseen.VanBeek

/-- One more than the integer part of a million times
`(1 + x/(32y))^(-32)` for positive denominator `y`. -/
def expUnits (x y : ℕ) : ℕ :=
  1 + 1000000 * (32 * y) ^ 32 / (32 * y + x) ^ 32

/-- Numerator of the kernel bound on frequency column `i < 100`. -/
def kernelNum (i : ℕ) : ℕ :=
  if i < 50 then 105 else 3142 * (i + 1) * (100 - i) * (40000 + 5 * (100 - i) ^ 2)

/-- Denominator of the kernel bound on frequency column `i < 100`. -/
def kernelDen (i : ℕ) : ℕ :=
  if i < 50 then 100 else 1000 * 10000 * 40000

/-- The unweighted Taylor bound in row `10 ≤ d < 70`, column `i < 100`,
with an exponential rounded upward in millionths, has this numerator
and denominator `38400 d³`. -/
def taylorNum (d i : ℕ) : ℕ :=
  let x := 25 * i * i * (99 - i)
  let y := 8 * (d + 1) ^ 2 * 100
  let r := max 20000 (3 * (10000 - (d + 1) ^ 2))
  12500 * (i + 1) ^ 2 * (800 + 15 * (i + 1)) * expUnits (x * r) (y * 30000)

/-- Numerator for the unweighted modulus bound in row `10 ≤ d < 70`,
column `1 ≤ i < 100`, with two exponentials rounded upward in
millionths. Its denominator is `i d`. -/
def modulusNum (d i : ℕ) : ℕ :=
  let z := 25 * i * i
  let g := 8 * (d + 1) ^ 2
  (expUnits (z * (99 - i)) (g * 100) + expUnits z g) * 10000

/-- Rounded bound in millionths for row `10 ≤ d < 70`, column
`0 ≤ i < 100`. Use the Taylor expression alone at zero and the
minimum of the two rounded bounds elsewhere. -/
def cell (d i : ℕ) : ℕ :=
  let a := kernelNum i * taylorNum d i / (kernelDen i * (38400 * d ^ 3)) + 1
  if i = 0 then a else
    min a (kernelNum i * modulusNum d i / (kernelDen i * (i * d)) + 1)

private def partialRow (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => partialRow d i + cell d i

private def checkRows (a : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => decide (partialRow (a + i) 100 < 90000000) && checkRows a i

private theorem checkRows_spec {a n d : ℕ} (h : checkRows a n = true) (hd : a ≤ d)
    (hd' : d < a + n) : partialRow d 100 < 90000000 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases lt_or_eq_of_le (show d ≤ a + n by omega) with hlt | rfl
    · exact ih h.2 hlt
    exact h.1

/-- For every row from 10 through 69, the sum of the one hundred
integer cell bounds is strictly less than ninety million. The finite
sum equals the recursive sum by `Finset.sum_range_induction`. -/
theorem row_sum_lt {d : ℕ} (hd : 10 ≤ d) (hd' : d < 70) :
    (∑ i ∈ Finset.range 100, cell d i) < 90000000 := by
  rw [Finset.sum_range_induction (cell d) (partialRow d) rfl 100 (fun _ _ => rfl)]
  rcases lt_or_ge d 30 with h | h
  · exact checkRows_spec (n := 20) (by decide +kernel) hd h
  rcases lt_or_ge d 50 with h' | h'
  · exact checkRows_spec (n := 20) (by decide +kernel) h h'
  exact checkRows_spec (n := 20) (by decide +kernel) h' hd'

end BerryEsseen.VanBeek
