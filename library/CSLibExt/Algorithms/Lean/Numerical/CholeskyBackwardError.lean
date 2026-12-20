/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.LUBackwardError
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Floating-point Cholesky factorization

The factor that Cholesky factorization computes in floating point, as a predicate. In exact
arithmetic `A = Rᵀ R`, with `R` upper triangular, gives column by column

* `R(i, j) = (A(i, j) - ∑_{k<i} R(k, i) R(k, j)) / R(i, i)` for `i < j`,
* `R(j, j) = √(A(j, j) - ∑_{k<j} R(k, j)²)`,

and the algorithm evaluates each sum by subtracting the rounded products one at a time, in
increasing order of `k`, rounding every operation, the square root included. This is the process
of J. H. Wilkinson, *A priori error analysis of algebraic processes*, §3, (3.1)–(3.3), written
for the factor `Rᵀ` there. `IsFlCholesky p A R` says that `R` is the factor so computed with
`p`-bit round to nearest (`Cslib.Algorithms.Lean.FloatingPoint.fl`, unbounded exponent) and that
no pivot, the argument of a square root, is zero or negative. The recurrences determine `R` from
`A`; the predicate avoids writing the recursion.

## Main definitions

* `IsFlCholesky`: the computed factor, with `subDotFl` for the floating-point `c - ∑ aₖ bₖ`.

## References

* [J. H. Wilkinson, *A priori error analysis of algebraic processes* (§3, (3.1)–(3.3),
  p. 631)][wilkinson1968apriori]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError

open Cslib.Algorithms.Lean.FloatingPoint Cslib.Algorithms.Lean.FloatingPoint.LUBackwardError

/-- **Factor computed by floating-point Cholesky factorization without breakdown.** Let $n$ and
$p$ be natural numbers, let $\mathrm{fl}$ round each real number to nearest, ties to even, to a
binary floating-point number with a $p$-bit significand and unbounded exponent, and let
$A = (a_{ij})$ and $\hat R = (\hat r_{ij})$ be real $n \times n$ matrices, with indices
$1, \dots, n$. For $i \le j$, let $s_{ij}$ be the number obtained from $a_{ij}$ by subtracting
the rounded products $\mathrm{fl}(\hat r_{ki} \hat r_{kj})$ for $k = 1, \dots, i - 1$, one at a
time in increasing order of $k$, rounding with $\mathrm{fl}$ after each subtraction (so
$s_{1j} = a_{1j}$). Then $\hat R$ is the factor computed from $A$ by Cholesky factorization in
this arithmetic, with every pivot positive, when $\hat r_{ij} = 0$ for $i > j$, and for every
$j$: $s_{jj} > 0$, $\hat r_{jj} = \mathrm{fl}(\sqrt{s_{jj}})$, and
$\hat r_{ij} = \mathrm{fl}(s_{ij} / \hat r_{ii})$ for $i < j$. Only the entries $a_{ij}$ with
$i \le j$ enter.

Source: derived here, after [J. H. Wilkinson, *A priori error analysis of algebraic processes*
(§3, (3.1)–(3.3), p. 631)][wilkinson1968apriori], which computes the transposed factor column by
column in this order. -/
structure IsFlCholesky (p : ℕ) {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- The computed factor is upper triangular. -/
  isUpperTriangular : R.IsUpperTriangular
  /-- Every pivot, the argument of a square root, is positive. -/
  pivot_pos : ∀ j, 0 < subDotFl p (A j j) (colSeq R j) (colSeq R j) j
  /-- A diagonal entry is the rounded square root of its pivot. -/
  diag_eq : ∀ j, R j j = fl p √(subDotFl p (A j j) (colSeq R j) (colSeq R j) j)
  /-- An entry above the diagonal is the rounded quotient by the diagonal entry of its row. -/
  apply_eq_of_lt : ∀ i j, i < j →
    R i j = fl p (subDotFl p (A i j) (colSeq R i) (colSeq R j) i / R i i)

end Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError
