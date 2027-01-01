/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.GroupTheory.OrderOfElement

public section

namespace WantedExt.RingTheory.ScalarDilationOrbitPolynomialWanted

open scoped BigOperators

/-- **Orbit polynomial of a scalar dilation.** Let $\mathbb F_q$ be a finite field
and let $a \in \mathbb F_q^\times$ with $a \ne 1$. Writing $k$ for the
multiplicative order of $a$, the orbit polynomial of $1$ under $X \mapsto aX$
is $P_a(X) = \prod_{i=0}^{k-1} (X - a^i) \in \mathbb F_q[X]$.

The finiteness assumption on the field guarantees that the multiplicative order $k$ of $a$ is
positive, so the product has the $k$ factors of the page; the statement's terms do not refer to it.

Source: Lucas Reis, *The action of $\mathrm{GL}_2(\mathbb F_q)$ on irreducible
polynomials over $\mathbb F_q$*, arXiv:1608.03915v2 (2016), §3.1, Theorem 3, p. 6. -/
def_wanted orbitPolynomial {F : Type*} [Field F] [_h : Finite F] (a : Fˣ) (_ha : a ≠ 1) :
    {P : Polynomial F //
      P = ∏ i ∈ Finset.range (orderOf a), (Polynomial.X - Polynomial.C ((a : F) ^ i))}

end WantedExt.RingTheory.ScalarDilationOrbitPolynomialWanted
