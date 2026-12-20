/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# A Lagrange interpolation identity for `(T - x) ^ n`

For distinct nodes `α 0, …, α n` in a field, the leading coefficient of the degree-`n` polynomial
`(T - X) ^ n` is `(-1) ^ n`, and Lagrange interpolation expresses this coefficient as the divided
difference `∑ j, (T - α j) ^ n / ∏ i ≠ j, (α j - α i)`.

## Main results

* `Lagrange.sum_sub_pow_mul_inv_prod_sub_eq_neg_one_pow`: the identity.
-/

@[expose] public section

namespace Lagrange

/-- Over a field `F`, for injective nodes `α : Fin (n + 1) → F` and any `T`,
`∑ j, (T - α j) ^ n * (∏ i ≠ j, (α j - α i))⁻¹ = (-1) ^ n`. -/
theorem sum_sub_pow_mul_inv_prod_sub_eq_neg_one_pow {F : Type*} [Field F] {n : ℕ}
    (α : Fin (n + 1) → F) (hα : Function.Injective α) (T : F) :
    ∑ j : Fin (n + 1), (T - α j) ^ n * (∏ i ∈ Finset.univ.erase j, (α j - α i))⁻¹ =
      (-1 : F) ^ n := by
  open Polynomial Finset Lagrange in
  have hvs : Set.InjOn α (Finset.univ : Finset (Fin (n + 1))) :=
    Function.Injective.injOn hα
  open Polynomial in
  set P : F[X] := (C T - X) ^ n
  have heval : ∀ j : Fin (n + 1), P.eval (α j) = (T - α j) ^ n := by
    intro j; simp [P, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hCTX_lc : (Polynomial.C T - Polynomial.X : F[X]).leadingCoeff = -1 := by
    have h : (Polynomial.C T - Polynomial.X : F[X]) = -(Polynomial.X - Polynomial.C T) := by ring
    rw [h, Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X_sub_C]
  have hlc_pow_ne : (Polynomial.C T - Polynomial.X : F[X]).leadingCoeff ^ n ≠ 0 := by
    rw [hCTX_lc]
    exact pow_ne_zero _ (by norm_num : (-1 : F) ≠ 0)
  have hnd : P.natDegree = n := by
    simp only [P]
    rw [Polynomial.natDegree_pow' hlc_pow_ne]
    have : (Polynomial.C T - Polynomial.X : F[X]).natDegree = 1 := by
      have h : (Polynomial.C T - Polynomial.X : F[X]) = -(Polynomial.X - Polynomial.C T) := by ring
      rw [h, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    rw [this]; ring
  have hcoeff : P.coeff n = (-1 : F) ^ n := by
    have : P.leadingCoeff = (-1 : F) ^ n := by
      simp only [P]
      rw [Polynomial.leadingCoeff_pow' hlc_pow_ne, hCTX_lc]
    rwa [Polynomial.leadingCoeff, hnd] at this
  have hPne : P ≠ 0 := by
    simp only [P]
    exact pow_ne_zero _ (by
      intro h
      have := congr_arg Polynomial.leadingCoeff h
      simp [hCTX_lc] at this)
  have hdeg : P.degree < ↑(Finset.card (Finset.univ : Finset (Fin (n + 1)))) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Polynomial.degree_eq_natDegree hPne, hnd]
    exact_mod_cast Nat.lt_succ_iff.mpr le_rfl
  have key := Lagrange.coeff_eq_sum hvs hdeg
  simp only [Finset.card_univ, Fintype.card_fin, show n + 1 - 1 = n from rfl] at key
  rw [← hcoeff, key]
  apply Finset.sum_congr rfl
  intro j _
  rw [heval, div_eq_mul_inv]

end Lagrange
