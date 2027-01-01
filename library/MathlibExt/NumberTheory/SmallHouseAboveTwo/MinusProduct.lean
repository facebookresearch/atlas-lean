/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.SmallHouseAboveTwo.FixedInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A weighted polynomial inequality with a plus sign: the test

This module defines the polynomials `minusProduct` and `minusWeight` and a test `minusTest` on
rectangles. If a rectangle `a × b` passes the test, then for `x` in `a`, `y` in `b` and
`z = (x ^ 2 - 2 + y) / 4` the absolute value of `minusProduct x z * minusWeight x` is less than
`minusWeight y` (`lt_of_minusTest`). The rectangles `range.left × range.left` and
`range.left × range.right` satisfy `covered minusTest 10` (`covered_minusTest_left_left`,
`covered_minusTest_left_right`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SmallHouseAboveTwo

open FixedInterval

/-- The polynomial $z^2 (z - 1) (z - x + 1) (1 + (z - 1)(z - x)) (z (z - x) + x - 2)
(1 + z + (z - x) z (z^2 - z - 1))$, written as a product of seven factors. The name refers to the
case `e = -1` of `isExceptionalHouse_of_frobenius`, where `z = (x ^ 2 - 2 + y) / 4`. -/
def minusProduct {R : Type*} [CommRing R] (x z : R) : R :=
  z * z * (z - 1) * (z - x + 1) * (1 + (z - 1) * (z - x)) * (z * (z - x) + x - 2) *
    (1 + z + (z - x) * z * (z * z - z - 1))

/-- The sextic polynomial
$95774 + 37316 x - 10839 x^2 - 37172 x^3 + 9330 x^4 + 5588 x^5 - 1533 x^6$. -/
noncomputable def minusWeight (x : ℝ) : ℝ :=
  95774 + 37316 * x - 10839 * x ^ 2 - 37172 * x ^ 3 + 9330 * x ^ 4 + 5588 * x ^ 5 - 1533 * x ^ 6

/-- An interval that contains the values of `minusWeight` on `a`, computed by Horner's rule in
`x - 1`. -/
def minusWeightOn (a : FixedInterval) : FixedInterval :=
  98464 + (a - 1) * ((a - 1) * ((a - 1) * (25368 + (a - 1) * (14275 - (a - 1) *
    (3610 + 1533 * (a - 1)))) - 33490) - 39816)

/-- `minusWeightOn a` contains the values of `minusWeight` on `a`. -/
private theorem encloses_minusWeightOn {a : FixedInterval} {x : ℝ} (p : a.Encloses x) :
    (minusWeightOn a).Encloses (minusWeight x) := by
  have c := encloses_ofNat
  have q := p.sub encloses_one
  rw [show minusWeight x = 98464 + (x - 1) * ((x - 1) * ((x - 1) * (25368 + (x - 1) * (14275 -
    (x - 1) * (3610 + 1533 * (x - 1)))) - 33490) - 39816) by unfold minusWeight; ring]
  exact (c 98464).add (q.mul ((q.mul ((q.mul ((c 25368).add (q.mul ((c 14275).sub
    (q.mul ((c 3610).add ((c 1533).mul q))))))).sub (c 33490))).sub (c 39816)))

/-- The test on the rectangle `a × b`. With intervals for `z = (x ^ 2 - 2 + y) / 4`, for
`z - x = ((x - 2) ^ 2 - 6 + y) / 4` and for `2 (2 z - x) = (x - 1) ^ 2 - 3 + y`, it compares the
product of the bounds of the absolute values of the eight factors of
`minusProduct x z * minusWeight x` with the lower bound of `minusWeight y`. -/
def minusTest (a b : FixedInterval) : Bool :=
  let z := quarter * (a * a - 2 + b)
  let h := quarter * ((a - 2) * (a - 2) - 6 + b)
  let w := (a - 1) * (a - 1)
  let s := w - 3 + b
  let zh := quarter * (quarter * (s * s) - a * a)
  z.absBound ^ 2 * (z - 1).absBound * (h + 1).absBound *
    (quarter * (quarter * ((s - 2) * (s - 2)) - w + 4)).absBound *
    (quarter * (quarter * (s * s) - (a - 2) * (a - 2) - 4)).absBound *
    (1 + z + zh * (z * (z - 1) - 1)).absBound * (minusWeightOn a).absBound <
    (2 ^ 30) ^ 7 * (minusWeightOn b).lowerBound

/-- A rectangle that passes `minusTest` consists of points `(x, y)` at which the absolute value of
`minusProduct x ((x ^ 2 - 2 + y) / 4) * minusWeight x` is less than `minusWeight y`. -/
theorem lt_of_minusTest {a b : FixedInterval} {x y : ℝ} (p : a.Encloses x)
    (q : b.Encloses y) (h : minusTest a b) :
    |minusProduct x ((x ^ 2 - 2 + y) / 4) * minusWeight x| < minusWeight y := by
  have one := encloses_one
  have two := encloses_ofNat 2
  have four := encloses_ofNat 4
  have hz : (quarter * (a * a - 2 + b)).Encloses ((x ^ 2 - 2 + y) / 4) := by
    convert encloses_quarter.mul (((p.mul p).sub two).add q) using 1; ring
  have hh : (quarter * ((a - 2) * (a - 2) - 6 + b)).Encloses ((x ^ 2 - 2 + y) / 4 - x) := by
    convert encloses_quarter.mul ((((p.sub two).mul (p.sub two)).sub (encloses_ofNat 6)).add q)
      using 1
    ring
  have hw := (p.sub one).mul (p.sub one)
  have hs := (hw.sub (encloses_ofNat 3)).add q
  have hzh : (quarter * (quarter * (((a - 1) * (a - 1) - 3 + b) * ((a - 1) * (a - 1) - 3 + b)) -
      a * a)).Encloses ((x ^ 2 - 2 + y) / 4 * ((x ^ 2 - 2 + y) / 4 - x)) := by
    convert encloses_quarter.mul ((encloses_quarter.mul (hs.mul hs)).sub (p.mul p)) using 1; ring
  have ha : (quarter * (quarter * (((a - 1) * (a - 1) - 3 + b - 2) *
      ((a - 1) * (a - 1) - 3 + b - 2)) - (a - 1) * (a - 1) + 4)).Encloses
      (1 + ((x ^ 2 - 2 + y) / 4 - 1) * ((x ^ 2 - 2 + y) / 4 - x)) := by
    convert encloses_quarter.mul (((encloses_quarter.mul ((hs.sub two).mul (hs.sub two))).sub
      hw).add four) using 1
    ring
  have hb : (quarter * (quarter * (((a - 1) * (a - 1) - 3 + b) * ((a - 1) * (a - 1) - 3 + b)) -
      (a - 2) * (a - 2) - 4)).Encloses
      ((x ^ 2 - 2 + y) / 4 * ((x ^ 2 - 2 + y) / 4 - x) + x - 2) := by
    convert encloses_quarter.mul (((encloses_quarter.mul (hs.mul hs)).sub
      ((p.sub two).mul (p.sub two))).sub four) using 1
    ring
  refine abs_lt_of_lt_lowerBound (encloses_minusWeightOn q) ?_ (of_decide_eq_true h)
  generalize (x ^ 2 - 2 + y) / 4 = z at *
  have hc := (one.add hz).add (hzh.mul ((hz.mul (hz.sub one)).sub one))
  have e (s : ℝ) : s ^ 8 * |minusProduct x z * minusWeight x| = (s * |z|) ^ 2 * (s * |z - 1|) *
      (s * |z - x + 1|) * (s * |1 + (z - 1) * (z - x)|) * (s * |z * (z - x) + x - 2|) *
      (s * |1 + z + z * (z - x) * (z * (z - 1) - 1)|) * (s * |minusWeight x|) := by
    simp only [minusProduct, abs_mul]
    rw [show (z - x) * z * (z * z - z - 1) = z * (z - x) * (z * (z - 1) - 1) by ring]
    ring
  rw [e]
  push_cast
  gcongr
  exacts [hz.abs_le_absBound, (hz.sub one).abs_le_absBound, (hh.add one).abs_le_absBound,
    ha.abs_le_absBound, hb.abs_le_absBound, hc.abs_le_absBound,
    (encloses_minusWeightOn p).abs_le_absBound]

/-- The rectangle `range.left × range.left` satisfies `covered minusTest 10`. -/
theorem covered_minusTest_left_left : covered minusTest 10 range.left range.left := by
  decide +kernel

/-- The rectangle `range.left × range.right` satisfies `covered minusTest 10`. -/
theorem covered_minusTest_left_right : covered minusTest 10 range.left range.right := by
  decide +kernel

end MathlibExt.NumberTheory.SmallHouseAboveTwo
