/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.Algebra.Polynomial.FoldedWronskian

namespace Polynomial

/-- **Folded and classical Wronskian criteria.** Let $f_1,\ldots,f_r$ be polynomials of degree
less than $k$ over a finite field $F$, allowing the zero polynomial. For every nonzero $γ$ of
multiplicative order greater than $k$, the family is linearly independent over $F$ exactly when
the polynomial determinant with entries $f_j(γ^i X)$, $0 ≤ i < r$, is nonzero. If the
characteristic is at least $k$, the same criterion uses the ordinary derivatives of orders
$0,\ldots,r-1$ instead. Both empty determinants are one.

Source: V. Guruswami and S. Kopparty, [*Explicit Subspace
Designs*](https://www.math.utoronto.ca/~swastik/subspace-designs.pdf), March 2013, Lemmas 10
and 12. For polynomials of degree below $m$, Lemma 10 states the ordinary criterion when $m$ is
strictly smaller than the characteristic, and Lemma 12 states the folded criterion when $m<q$
and the folding element generates the multiplicative group of the field of size $q$. The
ordinary boundary $k=\operatorname{char}(F)$ and the empty family are included in the statement
requested here.

Source: M. A. Forbes and V. Guruswami, [*Dimension Expanders via Rank
Condensers*](https://arxiv.org/pdf/1411.7455v1), arXiv:1411.7455v1 (2014), Construction 2.7 and
Proposition 6.2. They use order at least $n$ and show that the folded matrix of independent
degree-below-$n$ polynomials has nonzero determinant. Here the requested equivalence uses the
stricter order hypothesis $k<\operatorname{ord}(\gamma)$.

Source: A. Bostan and P. Dumas, [*Wronskians and Linear
Independence*](https://arxiv.org/pdf/1301.6598v1), January 24, 2013, discussion following
Theorem 2, for the positive-characteristic criterion over the field of constants. -/
public theorem_wanted foldedWronskian_criterion {F : Type*} [Field F] [Finite F] {r k : ℕ}
    (f : Fin r → F[X]) (hd : ∀ j, (f j).degree < k) :
    (∀ γ : Fˣ, k < orderOf γ → (LinearIndependent F f ↔ foldedWronskian γ f ≠ 0)) ∧
      (k ≤ ringChar F → (LinearIndependent F f ↔ MetaMathlibExt.polynomialWronskian f ≠ 0))

end Polynomial
