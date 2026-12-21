/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Resultant identity for pairwise products

For a commutative ring $R$ and elements $\alpha_1, \dots, \alpha_m$ and $\beta_1, \dots, \beta_n$
of $R$, the product of the factors $1 - \alpha_i \beta_j x$ over all pairs $(i, j)$ is, up to the
sign $(-1)^{mn}$, the resultant with formal degrees $m$ and $n$ of $\prod_i (1 - \alpha_i y)$ and
$\prod_j (y - \beta_j x)$, read as polynomials in $y$ over $R[x]$.

## Main results

* `MetaMathlibExt.prod_one_sub_mul_eq_resultant_of_commRing`: the identity over a commutative
  ring.
* `MetaMathlibExt.prod_one_sub_mul_eq_resultant`: the identity over a field of characteristic
  zero, deduced from the first; its proof does not use the characteristic.

## Implementation notes

The resultant is `Polynomial.resultant` with explicit formal degrees, taken in the outer variable of
a polynomial over `R[X]`. The proof splits the resultant over the monic linear factors
$y - \beta_j x$ (`Polynomial.resultant_prod_left`, `Polynomial.resultant_X_sub_C_left`) and swaps
its arguments (`Polynomial.resultant_comm`).

## References

* [I. M. Gessel and I. Kar, *Binomial Convolutions for Rational Power Series*
  (§6, Theorem 14)][gessel2024binomial]
-/

namespace MetaMathlibExt

open Polynomial

/-- **Resultant identity for pairwise products over a commutative ring.** Let $R$ be a commutative
ring, let $m, n \ge 0$ be integers, and let $\alpha_1, \dots, \alpha_m$ and
$\beta_1, \dots, \beta_n$ be elements of $R$. Regard $f(y) = \prod_{i=1}^{m} (1 - \alpha_i y)$ and
$g(y) = \prod_{j=1}^{n} (y - \beta_j x)$ as polynomials in $y$ with coefficients in the polynomial
ring $R[x]$, and let $\operatorname{Res}_{m,n}(f, g)$ be the determinant of their Sylvester matrix
formed with the formal degrees $m$ and $n$. Then in $R[x]$

$$
\prod_{i=1}^{m} \prod_{j=1}^{n} (1 - \alpha_i \beta_j x) = (-1)^{mn} \operatorname{Res}_{m,n}(f, g).
$$

Source: [I. M. Gessel and I. Kar, *Binomial Convolutions for Rational Power Series*
(§6, Theorem 14, p. 19)][gessel2024binomial], stated there in the paper's setting of a field of
characteristic $0$ (§1, p. 2). -/
public theorem prod_one_sub_mul_eq_resultant_of_commRing {R : Type*} [CommRing R] (m n : ℕ)
    (α : Fin m → R) (β : Fin n → R) :
    ∏ i, ∏ j, (1 - Polynomial.C (α i * β j) * Polynomial.X) =
      (-1) ^ (m * n) * Polynomial.resultant
        (∏ i, (1 - Polynomial.C (Polynomial.C (α i)) * Polynomial.X))
        (∏ j, (Polynomial.X - Polynomial.C (Polynomial.C (β j) * Polynomial.X))) m n := by
  nontriviality R
  let f : R[X][X] := ∏ i, (1 - C (C (α i)) * X)
  have hf : f.natDegree ≤ m := by
    refine (natDegree_prod_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ ?_).trans (by simp))
    exact (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  let g (j : Fin n) : R[X][X] := X - C (C (β j) * X)
  have hg : (∏ j, g j).natDegree = n := by
    simp only [g, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  -- Split the resultant over the monic linear factors and evaluate `f` at their roots.
  have hres := resultant_prod_left Finset.univ g f m (by simp [g, -map_mul]) hf
  rw [hg] at hres
  simp only [g, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hf] at hres
  rw [Nat.mul_comm m n, ← resultant_comm, hres, Finset.prod_comm]
  simp only [f, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, map_mul, mul_assoc]

-- The proof does not use `[CharZero K]`: `prod_one_sub_mul_eq_resultant_of_commRing` states the
-- identity over every commutative ring.
/-- **Resultant identity for pairwise products.** Let $K$ be a field of characteristic $0$, let
$m, n \ge 0$ be integers, and let $\alpha_1, \dots, \alpha_m$ and $\beta_1, \dots, \beta_n$ be
elements of $K$. Regard $f(y) = \prod_{i=1}^{m} (1 - \alpha_i y)$ and
$g(y) = \prod_{j=1}^{n} (y - \beta_j x)$ as polynomials in $y$ with coefficients in $K[x]$,
and let $\operatorname{Res}_{m,n}(f, g)$ be the determinant of their Sylvester matrix formed with
the formal degrees $m$ and $n$. Then in $K[x]$

$$
\prod_{i=1}^{m} \prod_{j=1}^{n} (1 - \alpha_i \beta_j x) = (-1)^{mn} \operatorname{Res}_{m,n}(f, g).
$$

With $U(x) = \prod_{i=1}^{m} (1 - \alpha_i x)$ and $V(x) = \prod_{j=1}^{n} (1 - \beta_j x)$, these
are $f(y) = U(y)$ and $g(y) = y^n V(x / y)$, the form used in the source.

Source: Ira M. Gessel and Ishan Kar, *Binomial Convolutions for Rational Power Series*,
Journal of Integer Sequences 27 (2024), Article 24.1.3, Theorem 14 (`jis-2024-24.1.3-thm-14`). -/
@[nolint unusedArguments]
public theorem prod_one_sub_mul_eq_resultant {K : Type*} [Field K] [CharZero K] (m n : ℕ)
    (α : Fin m → K) (β : Fin n → K) :
    ∏ i, ∏ j, (1 - Polynomial.C (α i * β j) * Polynomial.X) =
      (-1) ^ (m * n) * Polynomial.resultant
        (∏ i, (1 - Polynomial.C (Polynomial.C (α i)) * Polynomial.X))
        (∏ j, (Polynomial.X - Polynomial.C (Polynomial.C (β j) * Polynomial.X))) m n :=
  prod_one_sub_mul_eq_resultant_of_commRing m n α β

end MetaMathlibExt
