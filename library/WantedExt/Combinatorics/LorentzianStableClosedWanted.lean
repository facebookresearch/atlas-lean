/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.LorentzianPolynomials

/-! # Closedness of the set of stable polynomials with nonnegative coefficients

A statement-only request: the set $S^d_n$ of homogeneous stable polynomials of degree $d$ with
nonnegative coefficients is closed in the space $H^d_n$ of homogeneous polynomials of degree $d$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted

namespace LorentzianPolynomials

/-- **Stable homogeneous polynomials with nonnegative coefficients form a closed set.** For all
natural numbers $n$ and $d$, the set $S^d_n$ of homogeneous stable polynomials of degree $d$ in
$\mathbb{R}[w_1, \dots, w_n]$ with nonnegative coefficients is a closed subset of the space
$H^d_n$ of homogeneous polynomials of degree $d$ in $\mathbb{R}[w_1, \dots, w_n]$, with the
Euclidean topology on coefficients. Here a polynomial counts as stable if it is the zero polynomial
or has no zero $(z_1, \dots, z_n)$ with every $z_i$ in the open upper half-plane
$\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$; in particular the zero polynomial is stable.

Source: P. Brändén and J. Huh, *Lorentzian polynomials*, arXiv:1902.03719v8, Section 2 (p. 7),
which derives it from Hurwitz's theorem and refers to D. Wagner, *Multivariate stable
polynomials: theory and applications*, Bull. Amer. Math. Soc. (N.S.) 48 (2011), 53–84,
Section 2 (not read; unverified). -/
theorem_wanted isClosed_S (n d : ℕ) : IsClosed (S n d)

end LorentzianPolynomials

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted
