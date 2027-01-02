/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.EllipticCurveValidation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Public key validation tests

Over the field of order five, check infinity, noncanonical integers, the curve equation and the
order check on `y² = x³ + 1`. On `4x² + y² = 1 + 2x²y²`, check the identity, `(0,-1)` and
doubling `(2,0)`. Also recover any affine twisted Edwards solution with `y ≠ 1` for distinct
nonzero coefficients over a field with decidable equality and characteristic different from two.
-/

namespace Cslib.Crypto.PublicKey.EllipticCurveValidation.Tests

open WeierstrassCurve WeierstrassCurve.Affine

private instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private def W : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, 0, 1⟩

private instance instShortW : W.IsShortNF := ⟨rfl, rfl, rfl⟩

private instance instEllipticW : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide)⟩

example (order : Option ℕ) : ¬ weierstrass W order none := by simp [weierstrass]

-- The residue pairs of both out-of-range inputs are on the curve.
example : weierstrass W none (some (0, 1)) := by rw [weierstrass_partial_iff]; decide
example : ¬ weierstrass W none (some (5, 1)) := by rw [weierstrass_partial_iff]; decide
example : ¬ weierstrass W none (some (0, -1)) := by rw [weierstrass_partial_iff]; decide
example : ¬ weierstrass W none (some (0, 0)) := by rw [weierstrass_partial_iff]; decide

-- (4,0) has order two, so it passes the check for two but not the check for three.
example : weierstrass W (some 2) (some (4, 0)) := by
  refine ⟨by decide, by decide, (equation_iff ..).mpr (by decide), ?_⟩
  simp only [Option.mem_some_iff, forall_eq', two_smul, Point.mk]
  exact Point.add_self_of_Y_eq (by decide)

example : ¬ weierstrass W (some 3) (some (4, 0)) := by
  rintro ⟨_, _, h, horder⟩
  have h₂ : Point.mk h + Point.mk h = 0 := Point.add_self_of_Y_eq (by decide)
  have h₃ := horder 3 rfl
  rw [show 3 = 2 + 1 from rfl, succ_nsmul, two_smul, h₂, zero_add] at h₃
  exact Point.some_ne_zero _ h₃

private instance instTwoNeZero : NeZero (2 : ZMod 5) := ⟨by decide⟩

private def T : TwistedEdwardsCurve (ZMod 5) := ⟨4, 2, by decide, by decide, by decide⟩

example : edwards T none 0 1 := (edwards_partial_iff T 0 1).mpr T.equation_zero_one
example (n : ℕ) : ¬ edwards T (some n) 0 1 := by simp [edwards]
example : ¬ edwards T none 0 0 := by simp [edwards_partial_iff, TwistedEdwardsCurve.Equation]

example : edwards T (some 2) 0 (-1) := by
  refine ⟨by simp [TwistedEdwardsCurve.Equation], ?_⟩
  have hy : (-1 : ZMod 5) ≠ 1 := by decide
  simp only [Option.mem_some_iff, forall_eq', two_smul, edwardsPoint, dite_eq_right hy, Point.mk]
  exact ⟨by decide, Point.add_self_of_Y_eq (by simp [negY, edwardsModel])⟩

-- The Weierstrass chart and the affine Edwards law give the same double.
example : T.add (2, 0) (2, 0) = (0, -1) := by
  simp [TwistedEdwardsCurve.add]
  decide

example :
    let P := edwardsPoint T (x := 2) (y := 0) (by unfold TwistedEdwardsCurve.Equation; decide)
    P + P = edwardsPoint T (x := 0) (y := -1) (by simp [TwistedEdwardsCurve.Equation]) := by
  decide +kernel

-- Check the inverse change of coordinates, including x = 0, y = -1.
example {K : Type*} [field : Field K] [h2 : NeZero (2 : K)] [dec : DecidableEq K]
    (E : TwistedEdwardsCurve K) {x y : K} (h : E.Equation x y) (hy : y ≠ 1) :
    match edwardsPoint E h with
    | .zero => False
    | .some u v _ =>
      2 * v / (u ^ 2 + 2 * (E.a + E.d) * u + (E.a - E.d) ^ 2) = x ∧
        (u - (E.a - E.d)) / (u + (E.a - E.d)) = y := by
  have hden := sub_ne_zero.mpr (Ne.symm hy)
  have he := sub_ne_zero.mpr E.a_ne_d
  have hf : E.a - E.d * y ^ 2 ≠ 0 := by
    intro hf
    have hsq : y ^ 2 = 1 := by
      unfold TwistedEdwardsCurve.Equation at h
      linear_combination h - x ^ 2 * hf
    exact he (by simpa [hsq] using hf)
  rw [edwardsPoint, dite_eq_right hy]
  dsimp only [Point.mk]
  let u := (E.a - E.d) * (1 + y) / (1 - y)
  have hq : u ^ 2 + 2 * (E.a + E.d) * u + (E.a - E.d) ^ 2 =
      2 ^ 2 * (E.a - E.d) * (E.a - E.d * y ^ 2) / (1 - y) ^ 2 := by
    dsimp [u]
    field_simp
    ring
  have hu : u + (E.a - E.d) = 2 * (E.a - E.d) / (1 - y) := by
    dsimp [u]
    field_simp
    ring
  rw [hq, hu]
  constructor <;> field_simp
  ring

end Cslib.Crypto.PublicKey.EllipticCurveValidation.Tests
