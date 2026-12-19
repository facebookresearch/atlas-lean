/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.InterpolationInExponent

/-!
# Tests for Lagrange interpolation in the exponent

Concrete Lagrange coefficients in `ZMod 5`, recovery of the constant term of a line from two of
its values, the empty set of nodes, and interpolation in the exponent in the additive group
`ZMod 5` written multiplicatively.
-/

namespace Cslib.Crypto.PublicKey.InterpolationInExponentTests

open Cslib.Crypto.PublicKey Polynomial

instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- At the nodes `{1, 2}` of `ZMod 5`, the coefficient of `1` at `0` is `(0 - 2) / (1 - 2) = 2`. -/
theorem eval_basis_one : (Lagrange.basis ({1, 2} : Finset (ZMod 5)) id 1).eval 0 = 2 := by
  rw [Lagrange.basis_pair_left (by decide), Lagrange.basisDivisor, eval_mul, eval_C, eval_sub,
    eval_X, eval_C, ← div_eq_inv_mul, div_eq_iff (by decide)]
  decide

/-- At the nodes `{1, 2}` of `ZMod 5`, the coefficient of `2` at `0` is `(0 - 1) / (2 - 1) = 4`. -/
theorem eval_basis_two : (Lagrange.basis ({1, 2} : Finset (ZMod 5)) id 2).eval 0 = 4 := by
  rw [Lagrange.basis_pair_right (by decide), Lagrange.basisDivisor, eval_mul, eval_C, eval_sub,
    eval_X, eval_C, ← div_eq_inv_mul, div_eq_iff (by decide)]
  decide

/-- With no nodes, the empty product makes every coefficient `1`. -/
example (x j : ZMod 5) : (Lagrange.basis (∅ : Finset (ZMod 5)) id j).eval x = 1 := by
  simp

/-- The constant term of a polynomial of degree at most one in `ZMod 5` is the combination of
its values at `1` and `2` with the coefficients above (Shamir reconstruction from two shares). -/
example (ω : (ZMod 5)[X]) (hω : ω.degree < 2) :
    ω.eval 0 = 2 * ω.eval 1 + 4 * ω.eval 2 := by
  have hcard : (({1, 2} : Finset (ZMod 5)).card : WithBot ℕ) = 2 := by
    rw [show ({1, 2} : Finset (ZMod 5)).card = 2 by decide]; rfl
  rw [eval_eq_sum_eval_basis_mul ({1, 2} : Finset (ZMod 5)) 0 (hcard ▸ hω),
    Finset.sum_pair (by decide), eval_basis_one, eval_basis_two]

/-- With no nodes, only the zero polynomial has degree less than `0`, and both sides vanish. -/
example (x : ZMod 5) : (0 : (ZMod 5)[X]).eval x =
    ∑ j ∈ (∅ : Finset (ZMod 5)), (Lagrange.basis ∅ id j).eval x * (0 : (ZMod 5)[X]).eval j :=
  eval_eq_sum_eval_basis_mul ∅ x (by simp)

/-- In the group `Multiplicative (ZMod 5)`, of order `5`, the generator `ofAdd 1` raised to the
value at `0` of a line is the product of the powers at the nodes `1` and `2`. -/
example (ω : (ZMod 5)[X]) (hω : ω.degree < 2) :
    gpow (Multiplicative.ofAdd (1 : ZMod 5)) (ω.eval 0) =
      ([1, 2].map fun j : ZMod 5 => gpow (gpow (Multiplicative.ofAdd (1 : ZMod 5)) (ω.eval j))
        ((Lagrange.basis ([1, 2] : List (ZMod 5)).toFinset id j).eval 0)).prod :=
  gpow_eval_eq_prod_gpow (by decide) (by decide) 0 (by simpa using hω)

end Cslib.Crypto.PublicKey.InterpolationInExponentTests
