/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.LorentzianPolynomials

/-! # Identifying two variables in a polynomial with M-convex support

This module asks for the closure of homogeneous polynomials with nonnegative coefficients
and M-convex support under identification of the last variable with any earlier one.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

/-- **Identifying two variables preserves M-convex supports.** Let $n \ge 1$ and $d \ge 0$ be
natural numbers. Let $w_1, \ldots, w_{n+1}$ be indeterminates and choose $i \in \{1, \ldots, n\}$.
For $k = n$ or $k = n+1$, let $M^d_k$ be the set of real homogeneous polynomials of degree $d$
in $w_1, \ldots, w_k$ with nonnegative coefficients and M-convex support.

The support consists of the exponent vectors of the terms with nonzero coefficient. It is
M-convex if, for any two of its vectors $\alpha, \beta$ and any coordinate where $\alpha$
exceeds $\beta$, one can move a unit in $\alpha$ from that coordinate to one where $\alpha$
is smaller than $\beta$ and still obtain a vector in the support. The empty support qualifies,
so the zero polynomial is included for every $d$.

Given $g \in M^d_{n+1}$, replace $w_{n+1}$ by $w_i$ and leave the first $n$ variables fixed.
Then $g(w_1, \ldots, w_n, w_i) \in M^d_n$. The choice of $i$ already enforces $n \ge 1$.

Source: [P. Brändén and J. Huh, *Lorentzian polynomials* (arXiv:1902.03719v8, §2.1, pp. 9–10,
aggregation in the proof of Lemma 2.8, and proof of Theorem 2.10, case (III),
pp. 12–13)][brandenhuh2024lorentzian]. For aggregation they cite Kobayashi, Murota and Tanaka,
their reference KMT07, Lemma 9 (not read; unverified). -/
theorem_wanted identification_mem_M {n d : ℕ} (i : Fin n) (g : H (n + 1) d)
    (hg : g ∈ M (n + 1) d) :
    ⟨MvPolynomial.rename (Fin.lastCases i id) g.1, g.2.rename_isHomogeneous⟩ ∈ M n d

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
