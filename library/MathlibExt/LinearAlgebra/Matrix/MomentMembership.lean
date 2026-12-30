/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Moments of a matrix and the moment membership problem

The moments of a square matrix over a ring are the traces of its powers. For a fixed subset `P` of
the ring, the moment membership problem asks whether all the moments of a given matrix lie in `P`.
This file states that condition, not a decision procedure for it.

Over a polynomial ring, `P` can be the set of the polynomials whose coefficients are all
nonnegative. This file defines that set for commutative and for noncommutative polynomials.

## Main definitions

* `Matrix.MomentMembership P A`: all the moments of the matrix `A` lie in `P`.
* `MvPolynomial.nonnegCoeffs σ R`: the polynomials over `R` in the commuting variables `σ` whose
  coefficients are all nonnegative.
* `FreeAlgebra.nonnegCoeffs R X`: the polynomials over `R` in the noncommuting variables `X` whose
  coefficients are all nonnegative.

## Implementation notes

The noncommutative polynomials are the elements of Mathlib's `FreeAlgebra R X`. The coefficient of
a word in such a polynomial is read in the monoid algebra of the free monoid of words, through
`FreeAlgebra.equivMonoidAlgebraFreeMonoid`.

`MvPolynomial.nonnegCoeffs σ ℤ` is the set underlying Mathlib's `MvPolynomial.coeffsIn σ M`, where
`M` consists of the nonnegative integers. `MvPolynomial.nonnegCoeffs` and `FreeAlgebra.nonnegCoeffs`
use the same formula, and ask only for a relation `≤` on the coefficients.

`Matrix.MomentMembership` is stated for rings, as in the reference, although it uses only the
semiring operations.

## References

* [G. De les Coves, J. Graf, A. Klingler and T. Netzer, *Positive moments forever: Undecidable and
  decidable cases*][delescoves2025moments]
-/

public section

namespace MvPolynomial

/-- **Polynomials with nonnegative coefficients.** Let $R$ be a commutative semiring with a relation
$\le$, such as $\mathbb{Z}$ with its usual order, and let $\sigma$ be a set of variables, finite or
infinite. This is the set of the polynomials over $R$ in the commuting variables $\sigma$ whose
coefficients are all nonnegative: $0 \le c$ for the coefficient $c$ of every monomial, which is $0$
if the monomial does not occur. For $R = \mathbb{Z}$ and the variables $x_1, \dots, x_d$ it is the
subset $\mathcal{P}_{\mathrm{coeff}}$ of $\mathbb{Z}[x_1, \dots, x_d]$.

Source: [G. De les Coves, J. Graf, A. Klingler and T. Netzer, *Positive moments forever: Undecidable
and decidable cases* (arXiv:2404.15053v2, Theorem 20)][delescoves2025moments]. -/
@[expose] def nonnegCoeffs (σ R : Type*) [CommSemiring R] [LE R] : Set (MvPolynomial σ R) :=
  {p | ∀ m : σ →₀ ℕ, 0 ≤ p.coeff m}

end MvPolynomial

namespace FreeAlgebra

/-- **Noncommutative polynomials with nonnegative coefficients.** Let $R$ be a commutative semiring
with a relation $\le$, such as $\mathbb{Z}$ with its usual order, and let $X$ be a set of variables,
finite or infinite. The noncommutative polynomials over $R$ in the variables $X$ are the elements of
the free algebra on $X$ over $R$: the finite linear combinations of words in $X$ with coefficients
in $R$, multiplied by concatenating words. This is the set of those whose coefficients are all
nonnegative: $0 \le c$ for the coefficient $c$ of every word, the empty one included, which is $0$
if the word does not occur. For $R = \mathbb{Z}$ and the variables $z_1, \dots, z_d$ it is the
subset $\mathcal{P}_{\mathrm{coeff}}$ of $\mathbb{Z}\langle z_1, \dots, z_d\rangle$.

Source: [G. De les Coves, J. Graf, A. Klingler and T. Netzer, *Positive moments forever: Undecidable
and decidable cases* (arXiv:2404.15053v2, Theorem 24)][delescoves2025moments]. -/
@[expose] def nonnegCoeffs (R X : Type*) [CommSemiring R] [LE R] : Set (FreeAlgebra R X) :=
  {p | ∀ w : FreeMonoid X, 0 ≤ (equivMonoidAlgebraFreeMonoid p).coeff w}

end FreeAlgebra

namespace Matrix

variable {m R : Type*} [Fintype m] [DecidableEq m] [Ring R]

/-- **The moment membership problem.** Let $R$ be a ring with identity, not necessarily commutative,
and let $A$ be a square matrix over $R$ whose rows and columns are indexed by a finite type `m`; a
matrix of size $s$ is the case where `m` is `Fin s`. The *$n$-th moment* of $A$, for $n \ge 0$, is
$\operatorname{tr}(A^n) \in R$. Here $A^0$ is the identity matrix, so the zeroth moment of a matrix
of size $s$ is $s \cdot 1$. For a fixed subset $P \subseteq R$ and a fixed size, the *moment
membership problem* asks, given $A$, whether all the moments of $A$ lie in $P$, the zeroth one
included. `MomentMembership P A` is this condition.

Source: [G. De les Coves, J. Graf, A. Klingler and T. Netzer, *Positive moments forever: Undecidable
and decidable cases* (arXiv:2404.15053v2, Section 2)][delescoves2025moments]. -/
@[expose] def MomentMembership (P : Set R) (A : Matrix m m R) : Prop :=
  ∀ n : ℕ, trace (A ^ n) ∈ P

end Matrix
