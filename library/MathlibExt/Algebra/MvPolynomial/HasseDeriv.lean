/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Multivariate Hasse derivatives

For a polynomial `P` in `n` variables over a field and a multi-index `α`, the Hasse derivative
`D^α P` is the coefficient of `Z^α` in the expansion of `P(X + Z)` in a second tuple of
indeterminates `Z`.

## Main definitions

* `MvPolynomial.hasseDeriv α P`: the Hasse derivative `D^α P`.

## Conventions

The variables are indexed by `Fin n` and a multi-index is a finitely supported map
`α : Fin n →₀ ℕ`. The expansion `P(X + Z)` is the image of `P` under the algebra map that sends
`X i` to `C (X i) + X i` in the polynomials in `n` variables over `F[X_1, …, X_n]`: the outer
variables are the `Z_i` and the coefficients are polynomials in the `X_i`. The original polynomial
P has coefficients in the field F; as a polynomial in Z, the expansion has coefficients in
F[X₁,…,Xₙ]. Every $n$ is allowed: the page takes $n \ge 1$, and for $n = 0$ there are no variables
and `hasseDeriv 0 P = P`.

## References

* [A. Bishnoi, *Some contributions to incidence geometry and the polynomial method* (equation (9.1)
  and the translated expansion immediately after it, p. 124)][bishnoi2016incidence]
  (not read; unverified)
* [M. Dhar, Z. Dvir and B. Lund, *Simple Proofs for Furstenberg Sets Over Finite Fields* (§2.2,
  Definition 7, p. 5)][dharDvirLund2021furstenberg] (not read; unverified)
* [Z. Dvir, S. Kopparty, S. Saraf and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers* (Definition 2 and (1),
  p. 6)][dvirEtAl2009multiplicitiesv1] (not read; unverified)
-/

public section

namespace MvPolynomial

/-- **Multivariate Hasse derivative.** Let $F$ be a field, $n$ a natural number and
$P \in F[X_1, \dots, X_n]$. For $\alpha \in \mathbb N^n$ write $Z^\alpha = \prod_i Z_i^{\alpha_i}$
for a second tuple of indeterminates $Z = (Z_1, \dots, Z_n)$. The Hasse derivative $D^\alpha P$ is
the polynomial in $F[X_1, \dots, X_n]$ determined by the expansion
$P(X + Z) = \sum_{\alpha \in \mathbb N^n} (D^\alpha P)(X) Z^\alpha$: it is the coefficient of
$Z^\alpha$ in $P(X + Z)$.

Source: as defined for $n \ge 1$ on the repository page *Multivariate Hasse derivative*
(`mixed-partial-derivatives-of-polynomials/hasse-multiplicity-at-a-point.md` under
`graph/roadmap/Algebra/polynomials`), which credits [A. Bishnoi, *Some contributions to incidence
geometry and the polynomial method* (equation (9.1) and the translated expansion immediately after
it, p. 124)][bishnoi2016incidence] (not read; unverified), [M. Dhar, Z. Dvir and B. Lund, *Simple
Proofs for Furstenberg Sets Over Finite Fields* (§2.2, Definition 7,
p. 5)][dharDvirLund2021furstenberg] (not read; unverified) and [Z. Dvir, S. Kopparty, S. Saraf
and M. Sudan, *Extensions to the Method of Multiplicities, with Applications to Kakeya Sets and
Mergers* (Definition 2 and (1), p. 6)][dvirEtAl2009multiplicitiesv1] (not read; unverified). -/
@[expose] noncomputable def hasseDeriv {n : ℕ} {F : Type*} [Field F] (α : Fin n →₀ ℕ)
    (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  (aeval (fun i => C (X i) + X i) P : MvPolynomial (Fin n) (MvPolynomial (Fin n) F)).coeff α

end MvPolynomial
