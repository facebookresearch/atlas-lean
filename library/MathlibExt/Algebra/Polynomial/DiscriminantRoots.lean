/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Fin

/-! # The product of the squared differences of an indexed family -/

@[expose] public section

namespace MathlibExt.Algebra.PolynomialDiscriminantRootsWanted

/-- The product of the squared differences of an indexed family, with one factor for each
unordered pair of distinct indices. The indexing retains repeated values, as polynomial roots
must be counted with multiplicity. -/
def rootDifferenceSquareProduct {B : Type*} [CommRing B] {n : ℕ} (α : Fin n → B) : B :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

/-- **The squared root-difference product is symmetric.** Permuting an indexed family does not
change the product of the squared differences over its unordered pairs.

This is a corollary of `Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod`: the sign squares to one.

Source: [J. S. Milne, *Fields and Galois Theory* (Theorem 5.36 and the application after
Remark 5.37(b), p. 79)][milne2022fields]. -/
theorem rootDifferenceSquareProduct_comp_perm {B : Type*} [CommRing B] {n : ℕ}
    (α : Fin n → B) (σ : Equiv.Perm (Fin n)) :
    rootDifferenceSquareProduct (α ∘ σ) = rootDifferenceSquareProduct α := by
  have h : ∏ i, ∏ j ∈ Finset.Ioi i, (α (σ i) - α (σ j)) =
      σ.sign * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) :=
    σ.prod_Ioi_comp_eq_sign_mul_prod (f := fun i j ↦ α i - α j) fun _ _ ↦ (neg_sub _ _).symm
  simp only [rootDifferenceSquareProduct, Function.comp_apply, Finset.prod_pow]
  rw [h, mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one,
    Int.cast_one, one_mul]

end MathlibExt.Algebra.PolynomialDiscriminantRootsWanted
