/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.EllipticCurveDoubleAdd
import Mathlib.Tactic.NormNum

/-!
# Tests for computing `2P + Q` without the `y`-coordinate of `P + Q`

On `y² = x³ + 17` over `ℚ`, with `P = (-1, 4)` and `Q = (2, 5)`: `P + Q = (-8/9, -109/27)`, and
both computations of `2P + Q` give the integral point `(5234, 378661)`, Eisenträger, Lauter and
Montgomery's with one multiplication, two squarings and two divisions and the doubling followed by
an addition with two multiplications, three squarings and two divisions. The main statement applies
to these points. The other branches of the affine doubling and addition are tested on
`y² = x³ - x`, whose points `(0, 0)`, `(1, 0)` and `(-1, 0)` have order `2`, and the addition of a
point to itself on `y² = x³ - x + 1`; on `y² = x³ + 17`, the doubling followed by an addition costs
otherwise when `Q = 2P` or `Q = -2P`, off its generic branches.
-/

set_option autoImplicit false

namespace Cslib.Crypto.PublicKey.EllipticCurveDoubleAdd

open Cslib.Algorithms.Lean WeierstrassCurve WeierstrassCurve.Affine

/-! ### The two computations on `y² = x³ + 17` -/

-- `P + Q = (-8/9, -109/27)`, by the chord branch of the affine addition.
example : affineAdd (0 : ℚ) (some (-1, 4)) (some (2, 5)) = ⟨some (-8/9, -109/27), ⟨1, 1, 1⟩⟩ :=
  affineAdd_some_of_ne (by norm_num) rfl (by norm_num) (by norm_num)

example : (doubleAdd (-1 : ℚ) 4 2 5).ret = (5234, 378661) := by
  simp only [doubleAdd, divT, sqT, mulT, TimeM.ret_bind, TimeM.ret_pure]
  norm_num

example : (doubleAdd (-1 : ℚ) 4 2 5).time = { mul := 1, sq := 2, div := 2 } :=
  rfl

example : (doubleThenAdd (0 : ℚ) (some (-1, 4)) (some (2, 5))).ret = some (5234, 378661) := by
  simp only [doubleThenAdd, affineDouble, affineAdd, divT, sqT, mulT, TimeM.ret_bind]
  norm_num

example : (doubleThenAdd (0 : ℚ) (some (-1, 4)) (some (2, 5))).time =
    { mul := 2, sq := 3, div := 2 } := by
  simp only [doubleThenAdd, affineDouble, affineAdd, divT, sqT, mulT, TimeM.time_bind]
  norm_num
  rfl

/-! ### The other branches, on `y² = x³ - x` -/

-- The point at infinity, and a point of order `2`, double to the point at infinity, at no cost.
example : affineDouble (-1 : ℚ) none = ⟨none, 0⟩ :=
  rfl

example : affineDouble (-1 : ℚ) (some (0, 0)) = ⟨none, 0⟩ := by
  simp only [affineDouble, mul_zero, ↓reduceIte]
  rfl

-- Adding the point at infinity returns the other point, and `P + (-P)` is the point at infinity.
example : affineAdd (-1 : ℚ) none (some (1, 0)) = ⟨some (1, 0), 0⟩ :=
  rfl

example : affineAdd (-1 : ℚ) (some (1, 0)) none = ⟨some (1, 0), 0⟩ :=
  rfl

example : affineAdd (-1 : ℚ) (some (1, 0)) (some (1, 0)) = ⟨none, 0⟩ := by
  simp only [affineAdd, neg_zero, ↓reduceIte]
  rfl

-- Adding a point to itself doubles it: on `y² = x³ - x + 1`, `(1, 1) + (1, 1) = (-1, 1)`, with the
-- cost of the tangent branch.
example : affineAdd (-1 : ℚ) (some (1, 1)) (some (1, 1)) = ⟨some (-1, 1), ⟨1, 2, 1⟩⟩ := by
  rw [show affineAdd (-1 : ℚ) (some (1, 1)) (some (1, 1)) = affineDouble (-1) (some (1, 1)) by
    simp only [affineAdd]
    norm_num]
  exact affineDouble_some (by norm_num) rfl (by norm_num) (by norm_num)

-- Off the generic branches the doubling followed by an addition costs otherwise. On `y² = x³ + 17`,
-- `2P = (137/64, -2651/512)` for `P = (-1, 4)`. For `Q = 2P` the addition doubles, with two
-- multiplications, four squarings and two divisions in all; for `Q = -2P` it returns the point at
-- infinity at no cost, after the doubling's one multiplication, two squarings and one division.
example : (affineDouble (0 : ℚ) (some (-1, 4))).ret = some (137/64, -2651/512) := by
  simp only [affineDouble, divT, sqT, mulT]
  norm_num

example : (doubleThenAdd (0 : ℚ) (some (-1, 4)) (some (137/64, -2651/512))).time =
    { mul := 2, sq := 4, div := 2 } := by
  simp only [doubleThenAdd, affineDouble, affineAdd, divT, sqT, mulT, TimeM.time_bind]
  norm_num
  rfl

example : (doubleThenAdd (0 : ℚ) (some (-1, 4)) (some (137/64, 2651/512))).ret = none := by
  simp only [doubleThenAdd, affineDouble, affineAdd, divT, sqT, mulT, TimeM.ret_bind]
  norm_num

example : (doubleThenAdd (0 : ℚ) (some (-1, 4)) (some (137/64, 2651/512))).time =
    { mul := 1, sq := 2, div := 1 } := by
  simp only [doubleThenAdd, affineDouble, affineAdd, divT, sqT, mulT, TimeM.time_bind]
  norm_num
  rfl

-- When `2P = 0`, the doubling followed by an addition returns `Q`, at no cost.
example : doubleThenAdd (-1 : ℚ) (some (0, 0)) (some (1, 0)) = ⟨some (1, 0), 0⟩ := by
  simp only [doubleThenAdd, affineDouble, mul_zero, ↓reduceIte]
  rfl

/-! ### The main statement on `y² = x³ + 17` -/

-- The curve `y² = x³ + 17` over `ℚ`.
private def W17 : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, 0, 17⟩

private instance : W17.IsShortNF :=
  ⟨rfl, rfl, rfl⟩

private instance : W17.IsElliptic :=
  ⟨by
    rw [isUnit_iff_ne_zero]
    norm_num [W17, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩

private theorem equation_P : W17.toAffine.Equation (-1) 4 := by
  rw [equation_iff]
  norm_num [W17]

private theorem equation_Q : W17.toAffine.Equation 2 5 := by
  rw [equation_iff]
  norm_num [W17]

private theorem equation_2PQ : W17.toAffine.Equation 5234 378661 := by
  rw [equation_iff]
  norm_num [W17]

-- The hypotheses of the main statement hold for these points, and it gives `2P + Q`.
example : 2 • Point.mk equation_P + Point.mk equation_Q = Point.mk equation_2PQ := by
  obtain ⟨-, h, -⟩ :=
    two_nsmul_add_of_X_ne (by simp [ringChar.eq_zero]) W17 equation_P equation_Q (by norm_num)
  obtain ⟨-, -, ⟨h₄, h2PQ⟩, -⟩ := h (by norm_num)
  rw [h2PQ]
  simp only [Point.mk, Point.some.injEq]
  norm_num

end Cslib.Crypto.PublicKey.EllipticCurveDoubleAdd
