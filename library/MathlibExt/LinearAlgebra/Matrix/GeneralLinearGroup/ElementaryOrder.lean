/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Powers and orders of elementary transvections

For distinct indices, transvections in a fixed position add their coefficients under
multiplication. The coefficient is recovered from that off-diagonal entry, so this
correspondence preserves the order of the coefficient in the additive group of the ring.
-/

public section

namespace Matrix.GeneralLinearGroup

open Matrix

variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R : Type*} [Ring R]

/-- Send an additive coefficient, viewed multiplicatively, to its transvection. -/
private def elementaryMonoidHom (i j : n) (hij : i ≠ j) : Multiplicative R →* GL n R where
  toFun a := elementary i j hij a.toAdd
  map_one' := elementary_zero i j hij
  map_mul' a b := (elementary_mul_same i j hij a.toAdd b.toAdd).symm

private theorem elementaryMonoidHom_injective (i j : n) (hij : i ≠ j) :
    Function.Injective (elementaryMonoidHom (R := R) i j hij) := by
  intro a b h
  have hab : elementary i j hij a.toAdd = elementary i j hij b.toAdd := h
  have hentry := congrArg (fun g : GL n R => (g : Matrix n n R) i j) hab
  apply Multiplicative.toAdd.injective
  simpa only [coe_elementary, Matrix.add_apply, Matrix.one_apply_ne hij,
    Matrix.single_apply_same, zero_add] using hentry

/-- The natural power of an elementary transvection multiplies its coefficient by the exponent
in the additive group of the ring. -/
@[simp]
theorem elementary_pow_eq (i j : n) (hij : i ≠ j) (a : R) (m : ℕ) :
    elementary i j hij a ^ m = elementary i j hij (m • a) := by
  change elementaryMonoidHom i j hij (Multiplicative.ofAdd a) ^ m =
    elementaryMonoidHom i j hij (Multiplicative.ofAdd (m • a))
  exact (map_pow (elementaryMonoidHom i j hij) (Multiplicative.ofAdd a) m).symm

/-- For any integer exponent, including negative exponents, the power of an elementary
transvection has coefficient given by integer scalar multiplication of the original coefficient. -/
@[simp]
theorem elementary_zpow_eq (i j : n) (hij : i ≠ j) (a : R) (m : ℤ) :
    elementary i j hij a ^ m = elementary i j hij (m • a) := by
  change elementaryMonoidHom i j hij (Multiplicative.ofAdd a) ^ m =
    elementaryMonoidHom i j hij (Multiplicative.ofAdd (m • a))
  exact (map_zpow (elementaryMonoidHom i j hij) (Multiplicative.ofAdd a) m).symm

/-- The order of an elementary transvection equals the additive order of its coefficient,
with both orders equal to zero in the infinite-order case. -/
theorem orderOf_elementary (i j : n) (hij : i ≠ j) (a : R) :
    orderOf (elementary i j hij a) = addOrderOf a := by
  change orderOf (elementaryMonoidHom i j hij (Multiplicative.ofAdd a)) = addOrderOf a
  rw [orderOf_injective _ (elementaryMonoidHom_injective (R := R) i j hij),
    orderOf_ofAdd_eq_addOrderOf]

end Matrix.GeneralLinearGroup
