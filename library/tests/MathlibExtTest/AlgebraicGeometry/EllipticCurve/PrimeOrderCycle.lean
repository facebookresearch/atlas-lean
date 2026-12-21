/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import MathlibExt.AlgebraicGeometry.EllipticCurve.PrimeOrderCycle

namespace WeierstrassCurve.Affine

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def shortCurve {p : ℕ} (a b : ZMod p) : Affine (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

private instance {p : ℕ} (a b : ZMod p) : (shortCurve a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

private theorem shortCurve_isElliptic {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    (h : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0) : (shortCurve a b).IsElliptic := by
  constructor
  rw [(shortCurve a b).Δ_of_isShortNF, isUnit_iff_ne_zero]
  exact h

private theorem natCard_shortCurve_point {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    [(shortCurve a b).IsElliptic] :
    Nat.card (shortCurve a b).Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card + 1 := by
  have h (xy : ZMod p × ZMod p) :
      (shortCurve a b).Equation xy.1 xy.2 ↔ xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b := by
    simp [equation_iff, shortCurve]
  rw [(shortCurve a b).natCard_point_eq_natCard_affineSolutions_add_one,
    Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_subtype]

-- Check nonsingularity by computing the three discriminants in their base fields.
private instance : (shortCurve (2 : ZMod 5) 1).IsElliptic :=
  shortCurve_isElliptic _ _ (by decide)

private instance : (shortCurve (1 : ZMod 7) 1).IsElliptic :=
  shortCurve_isElliptic _ _ (by decide)

private instance : (shortCurve (3 : ZMod 5) 2).IsElliptic :=
  shortCurve_isElliptic _ _ (by decide)

-- The numbers of affine solutions per x are (2, 2, 0, 2, 0) and (2, 0, 2, 0, 0, 0, 0).
private theorem card_five : Nat.card (shortCurve (2 : ZMod 5) 1).Point = 7 := by
  rw [natCard_shortCurve_point]
  decide

private theorem card_seven : Nat.card (shortCurve (1 : ZMod 7) 1).Point = 5 := by
  rw [natCard_shortCurve_point]
  decide

-- This curve has (0, 2, 2, 0, 0) affine solutions per x, plus infinity.
private theorem card_equal : Nat.card (shortCurve (3 : ZMod 5) 2).Point = 5 := by
  rw [natCard_shortCurve_point]
  decide

-- The public criterion accepts the independently counted cycle in either order.
example : IsPrimeOrderCycle (shortCurve (2 : ZMod 5) 1) (shortCurve (1 : ZMod 7) 1) :=
  (isPrimeOrderCycle_iff _ _).mpr ⟨by decide, card_five, card_seven⟩

example : IsPrimeOrderCycle (shortCurve (1 : ZMod 7) 1) (shortCurve (2 : ZMod 5) 1) :=
  (isPrimeOrderCycle_iff _ _).mpr ⟨by decide, card_seven, card_five⟩

-- Equal base fields are rejected even when both point counts match.
example : ¬ IsPrimeOrderCycle (shortCurve (3 : ZMod 5) 2) (shortCurve (3 : ZMod 5) 2) := by
  rw [isPrimeOrderCycle_iff, card_equal]
  decide

-- Keep the base fields distinct and break just one count, in each order.
example : ¬ IsPrimeOrderCycle (shortCurve (3 : ZMod 5) 2) (shortCurve (1 : ZMod 7) 1) := by
  rw [isPrimeOrderCycle_iff, card_equal, card_seven]
  decide

example : ¬ IsPrimeOrderCycle (shortCurve (1 : ZMod 7) 1) (shortCurve (3 : ZMod 5) 2) := by
  rw [isPrimeOrderCycle_iff, card_seven, card_equal]
  decide

end WeierstrassCurve.Affine
