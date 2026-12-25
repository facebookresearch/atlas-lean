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
# A weighted polynomial inequality with a minus sign

For real numbers `x` and `y` in `[-2, 413 / 125]` and `z = (x ^ 2 - 2 - y) / 4`, the absolute value
of `plusProduct x z * plusWeight x` is less than `plusWeight y` (`abs_plusProduct_mul_lt`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SmallHouseAboveTwo

open FixedInterval

/-- The polynomial $z^2 (z - 1)^3 (z - x + 1)^3 (1 + (z - 1)(z - x)) (z (z - x + 1) - 1)^2$, written
as a product of eleven factors. The name refers to the case `e = 1` of
`isExceptionalHouse_of_frobenius`, where `z = (x ^ 2 - 2 - y) / 4`. -/
def plusProduct {R : Type*} [CommRing R] (x z : R) : R :=
  z * z * (z - 1) * (z - 1) * (z - 1) * (z - x + 1) * (z - x + 1) * (z - x + 1) *
    (1 + (z - 1) * (z - x)) * (z * (z - x + 1) - 1) * (z * (z - x + 1) - 1)

/-- The cubic polynomial $18554 + 21645 x + 12561 x^2 + 2491 x^3$. -/
noncomputable def plusWeight (x : ℝ) : ℝ :=
  18554 + 21645 * x + 12561 * x ^ 2 + 2491 * x ^ 3

/-- An interval that contains the values of `plusWeight` on `a`, computed by Horner's rule in
`x + 1`. -/
private def plusWeightOn (a : FixedInterval) : FixedInterval :=
  6979 + (a + 1) * (3996 + (a + 1) * (5088 + 2491 * (a + 1)))

private theorem encloses_plusWeightOn {a : FixedInterval} {x : ℝ} (p : a.Encloses x) :
    (plusWeightOn a).Encloses (plusWeight x) := by
  have c := encloses_ofNat
  have q := p.add encloses_one
  rw [show plusWeight x = 6979 + (x + 1) * (3996 + (x + 1) * (5088 + 2491 * (x + 1))) by
    unfold plusWeight; ring]
  exact (c 6979).add (q.mul ((c 3996).add (q.mul ((c 5088).add ((c 2491).mul q)))))

/-- The test on the rectangle `a × b`. With intervals for `z = (x ^ 2 - 2 - y) / 4` and for
`z - x = ((x - 2) ^ 2 - 6 - y) / 4`, it compares the product of the bounds of the absolute values of
the twelve factors of `plusProduct x z * plusWeight x` with the lower bound of `plusWeight y`. -/
private def plusTest (a b : FixedInterval) : Bool :=
  let z := quarter * (a * a - 2 - b)
  let h := quarter * ((a - 2) * (a - 2) - 6 - b)
  z.absBound ^ 2 * (z - 1).absBound ^ 3 * (h + 1).absBound ^ 3 * (1 + (z - 1) * h).absBound *
    (z * (h + 1) - 1).absBound ^ 2 * (plusWeightOn a).absBound <
    (2 ^ 30) ^ 11 * (plusWeightOn b).lowerBound

private theorem lt_of_plusTest {a b : FixedInterval} {x y : ℝ} (p : a.Encloses x)
    (q : b.Encloses y) (h : plusTest a b) :
    |plusProduct x ((x ^ 2 - 2 - y) / 4) * plusWeight x| < plusWeight y := by
  have one := encloses_one
  have two := encloses_ofNat 2
  have hz : (quarter * (a * a - 2 - b)).Encloses ((x ^ 2 - 2 - y) / 4) := by
    convert encloses_quarter.mul (((p.mul p).sub two).sub q) using 1; ring
  have hh : (quarter * ((a - 2) * (a - 2) - 6 - b)).Encloses ((x ^ 2 - 2 - y) / 4 - x) := by
    convert encloses_quarter.mul ((((p.sub two).mul (p.sub two)).sub (encloses_ofNat 6)).sub q)
      using 1
    ring
  refine abs_lt_of_lt_lowerBound (encloses_plusWeightOn q) ?_ (of_decide_eq_true h)
  generalize (x ^ 2 - 2 - y) / 4 = z at *
  have e (s : ℝ) : s ^ 12 * |plusProduct x z * plusWeight x| = (s * |z|) ^ 2 * (s * |z - 1|) ^ 3 *
      (s * |z - x + 1|) ^ 3 * (s * |1 + (z - 1) * (z - x)|) * (s * |z * (z - x + 1) - 1|) ^ 2 *
      (s * |plusWeight x|) := by
    simp only [plusProduct, abs_mul]; ring
  rw [e]
  push_cast
  have hz' := hz.sub one
  gcongr
  exacts [hz.abs_le_absBound, hz'.abs_le_absBound, (hh.add one).abs_le_absBound,
    (one.add (hz'.mul hh)).abs_le_absBound, ((hz.mul (hh.add one)).sub one).abs_le_absBound,
    (encloses_plusWeightOn p).abs_le_absBound]

private theorem covered_plusTest : covered plusTest 13 range range := by decide +kernel

/-- If `x` and `y` lie in `[-2, 413 / 125]` and `z = (x ^ 2 - 2 - y) / 4`, then the absolute value
of `plusProduct x z * plusWeight x` is less than `plusWeight y`. -/
theorem abs_plusProduct_mul_lt {x y : ℝ} (hx : x ∈ Set.Icc (-2) (413 / 125))
    (hy : y ∈ Set.Icc (-2) (413 / 125)) :
    |plusProduct x ((x ^ 2 - 2 - y) / 4) * plusWeight x| < plusWeight y :=
  of_covered (P := fun x y ↦ |plusProduct x ((x ^ 2 - 2 - y) / 4) * plusWeight x| < plusWeight y)
    lt_of_plusTest covered_plusTest (encloses_range hx) (encloses_range hy)

end MathlibExt.NumberTheory.SmallHouseAboveTwo
