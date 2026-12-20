/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarPrimarySupports
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite original coprime scalar products

The recursively ordered product agrees with the native finite product.
Pairwise coprimality of the original scalars gives the head-versus-tail
coprimality needed for repeated binary CRT, and also gives coprimality for
arbitrary objectwise nonnegative powers. All hypotheses concern the original
integers rather than a requested decomposition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace CategoryTheory.ShortComplex

/-- The ordered finite product retains each original scalar. -/
def scalarFiniteProduct : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, t => t 0 * scalarFiniteProduct (fun i : Fin n => t i.succ)

/-- The ordered finite product is exactly the native finite product. -/
theorem scalarFiniteProduct_eq_prod {n : ℕ} (t : Fin n → ℤ) :
    scalarFiniteProduct t = ∏ i, t i := by
  induction n generalizing t with
  | zero => simp [scalarFiniteProduct]
  | succ n ih => simp [scalarFiniteProduct, Fin.prod_univ_succ, ih]

/-- Removing the first scalar retains pairwise coprimality of all remaining scalars. -/
theorem scalarCoprimeFactors_tail {n : ℕ} (t : Fin (n + 1) → ℤ)
    (h : Pairwise (fun i j => IsCoprime (t i) (t j))) :
    Pairwise (fun i j : Fin n => IsCoprime (t i.succ) (t j.succ)) := by
  intro i j hij
  apply h
  intro e
  apply hij
  apply Fin.ext
  exact Nat.succ.inj (congrArg Fin.val e)

/-- The original first scalar is coprime to the full original remaining product. -/
theorem scalarCoprimeFactors_head_product {n : ℕ} (t : Fin (n + 1) → ℤ)
    (h : Pairwise (fun i j => IsCoprime (t i) (t j))) :
    IsCoprime (t 0) (scalarFiniteProduct (fun i : Fin n => t i.succ)) := by
  rw [scalarFiniteProduct_eq_prod]
  apply IsCoprime.prod_right
  intro i hi
  apply h
  intro e
  exact (Nat.succ_ne_zero i.val) ((congrArg Fin.val e).symm)

/-- Arbitrary nonnegative original powers retain pairwise coprimality. -/
theorem scalarCoprimeFactors_powers {n : ℕ} (t : Fin n → ℤ) (r : Fin n → ℕ)
    (h : Pairwise (fun i j => IsCoprime (t i) (t j))) :
    Pairwise (fun i j => IsCoprime (t i ^ r i) (t j ^ r j)) := by
  intro i j hij
  exact (h hij).pow

/-- Objectwise scalar divisibility gives divisibility of the original ordered products. -/
theorem scalarFiniteProduct_dvd : {n : ℕ} → (t s : Fin n → ℤ) →
    (∀ i, t i ∣ s i) → scalarFiniteProduct t ∣ scalarFiniteProduct s
  | 0, _, _, _ => dvd_refl 1
  | n + 1, t, s, h =>
    mul_dvd_mul (h 0) (scalarFiniteProduct_dvd (fun i : Fin n => t i.succ)
      (fun i : Fin n => s i.succ) (fun i => h i.succ))

/-- Objectwise nonnegative power refinement divides the full original product. -/
theorem scalarFinitePowerProduct_dvd {n : ℕ} (t : Fin n → ℤ) (r s : Fin n → ℕ)
    (h : ∀ i, r i ≤ s i) :
    scalarFiniteProduct (fun i => t i ^ r i) ∣ scalarFiniteProduct (fun i => t i ^ s i) :=
  scalarFiniteProduct_dvd _ _ (fun i => scalarPower_dvd_of_le (t i) (h i))

end CategoryTheory.ShortComplex
