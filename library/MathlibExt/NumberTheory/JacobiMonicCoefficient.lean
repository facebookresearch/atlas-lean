/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Jacobi sums as coefficients of a polynomial character sum

## References

* K. Conrad, *L-functions for Gauss and Jacobi sums*, §4.
-/

open Polynomial Finset
open scoped Polynomial

namespace FiniteField
variable {F : Type*} [Field F] [Fintype F]

omit [Field F] in
private lemma split_coeff {n : ℕ} (w : (Fin (n + 1) → F) → ℂ) :
    ∑ c, w c = ∑ a : F, ∑ d : Fin n → F, w (Fin.cons a d) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => F)).sum_comp w, Fintype.sum_prod_type]
  rfl

private lemma higher_jacobi (χ φ : MulChar F ℂ) (h : χ ≠ 1 ∨ φ ≠ 1) (n : ℕ) :
    ∑ c : Fin (n + 2) → F, χ (c 0) * φ (1 + ∑ i, c i) = 0 := by
  classical
  rw [split_coeff]; simp_rw [split_coeff (n := n)]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  conv => lhs; enter [2,a]; rw [sum_comm]
  have inner (a : F) (c : Fin n → F) :
      ∑ b : F, χ a * φ (1 + (a + (b + ∑ i, c i))) = χ a * ∑ x : F, φ x := by
    rw [← mul_sum]
    congr 1
    convert Equiv.sum_comp (Equiv.addLeft (1+a+(∑ i, c i) : F)) (fun x : F => φ x) using 1
    apply sum_congr rfl; intro i _
    change φ (1 + (a + (i + ∑ j, c j))) = φ ((1 + a + ∑ j, c j) + i)
    congr 1; ring
  simp_rw [inner]
  rcases h with hχ | hφ
  · simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul,
      MulChar.sum_eq_zero_of_ne_one hχ, zero_mul, mul_zero]
  · simp [MulChar.sum_eq_zero_of_ne_one hφ]

/-- **Monic coefficients for the split quadratic modulus.** Let $\chi,\phi$ be complex
multiplicative characters of a finite field, not both trivial. For each degree $n$, sum
$\chi(P(0))\phi(P(1))$ over all monic degree-$n$ polynomials $P$, indexed by their free
coefficients. The constant coefficient of this generating series is one, its linear coefficient
is $\chi(-1)J(\chi,\phi)$, and every higher coefficient is zero.

Source: K. Conrad, [*L-functions for Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf), §4, pp. 4–5, especially (4.1). -/
public theorem jacobi_monic_coefficient (χ φ : MulChar F ℂ) (h : χ ≠ 1 ∨ φ ≠ 1) (n : ℕ) :
    (∑ c : Fin n → F, let P : F[X] := X ^ n + ∑ i : Fin n, monomial (i : ℕ) (c i)
      χ (P.eval 0) * φ (P.eval 1)) =
        match n with | 0 => 1 | 1 => χ (-1) * jacobiSum χ φ | _ + 2 => 0 := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero =>
      rw [split_coeff]; simp only [Fintype.sum_unique]
      simp only [zero_add, pow_one, Nat.reduceAdd, univ_unique, Fin.default_eq_zero, Fin.isValue,
        Fin.val_eq_zero, monomial_zero_left, sum_singleton, Fin.cons_zero, eval_add, eval_X, eval_C]
      rw [jacobiSum, mul_sum, ← Equiv.sum_comp (Equiv.neg F) (fun x => χ x * φ (1+x))]
      apply sum_congr rfl; intro x _
      change χ (-x) * φ (1 + -x) = _
      rw [← sub_eq_add_neg, ← neg_one_mul x, map_mul]; ring
    | succ n =>
      convert higher_jacobi χ φ h n using 1
      apply sum_congr rfl; intro c _
      simp [eval_finsetSum, Fin.sum_univ_succ]

-- The same sums indexed by the monic degree-`n` polynomials themselves, through Mathlib's
-- `monicEquivDegreeLT` and `degreeLTEquiv`. No docstring on purpose: this bridge adds no page.
public theorem jacobi_monic_coefficient_subtype (χ φ : MulChar F ℂ) (h : χ ≠ 1 ∨ φ ≠ 1)
    (n : ℕ) :
    let e := (monicEquivDegreeLT (R := F) n).trans (degreeLTEquiv F n).toEquiv
    let _inst := Fintype.ofEquiv (Fin n → F) e.symm
    (∑ A : {P : F[X] // P.Monic ∧ P.natDegree = n}, χ (A.val.eval 0) * φ (A.val.eval 1)) =
      if n = 0 then 1 else if n = 1 then χ (-1) * jacobiSum χ φ else 0 := by
  intro e _inst
  rw [← Equiv.sum_comp e.symm]
  refine (jacobi_monic_coefficient χ φ h n).trans ?_
  rcases n with _ | _ | n <;> simp

end FiniteField
