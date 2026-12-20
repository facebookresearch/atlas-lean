/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Monad
public import MathlibExt.Combinatorics.LorentzianPolynomials

/-! # Splitting a variable preserves M-convex supports

A statement-only request: substituting $w_n + w_{n+1}$ for the last variable $w_n$ maps the set
$M^d_n$ of homogeneous polynomials of degree $d$ with nonnegative coefficients and M-convex support
into $M^d_{n+1}$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted

namespace LorentzianPolynomials

/-- **Splitting a variable preserves M-convex supports.** Let $n \ge 1$ and $d$ be natural
numbers. If $f(w_1, \dots, w_n)$ lies in $M^d_n$, the set of homogeneous polynomials of degree $d$
with nonnegative coefficients and M-convex support, then the polynomial
$f(w_1, \dots, w_{n-1}, w_n + w_{n+1})$ in $n + 1$ variables lies in $M^d_{n+1}$. Here $n = m + 1$,
and the conclusion says that some element of $H^d_{n+1}$ is this polynomial and lies in
$M^d_{n+1}$.

Source: P. Brändén and J. Huh, *Lorentzian polynomials*, arXiv:1902.03719v8, the proofs of
Lemma 2.8 (p. 10) and Theorem 2.10 (p. 12), which derive it from Y. Kobayashi, K. Murota and
K. Tanaka, *Operations on M-convex functions on jump systems*, SIAM J. Discrete Math. 21 (2007),
107–129, Lemma 6 (not read; unverified). -/
theorem_wanted splitting_mem_M {m d : ℕ} (f : H (m + 1) d) (hf : f ∈ M (m + 1) d) :
    ∃ g : H (m + 2) d,
      g.1 = MvPolynomial.bind₁ (fun i : Fin (m + 1) =>
          if i = Fin.last m then
            MvPolynomial.X (Fin.last m).castSucc + MvPolynomial.X (Fin.last (m + 1))
          else MvPolynomial.X i.castSucc) f.1 ∧
        g ∈ M (m + 2) d

end LorentzianPolynomials

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted
