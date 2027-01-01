/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import MathlibExt.RingTheory.PowerSeries.DFinite

/-!
# D-finiteness of algebraic power series

The target bounds the differential order of a power series by its algebraic degree.
-/

public section

open Polynomial

namespace PowerSeries

/-- **D-finiteness of algebraic power series.** Let $K$ be a field of characteristic zero and
$y \in K[[x]]$. Suppose $y$ has degree $d \ge 1$ over $K(x)$: some irreducible polynomial
$P \in K[x][Y]$ of degree $d$ in $Y$ satisfies $P(x,y)=0$. Then $y$ is D-finite of order at
most $d$, meaning that $\sum_{j=0}^d p_j(x)y^{(j)}=0$ for polynomials $p_j \in K[x]$ with
$p_d \ne 0$, where $y^{(j)}$ denotes the $j$th formal derivative and $y^{(0)}=y$.

Source: [R. P. Stanley, *Differentiably finite power series*
(Theorem 2.1)][stanley1980differentiably] (not read; unverified);
[R. P. Stanley, *Enumerative Combinatorics*, vol. 2
(§6.4, Theorem 6.4.6)][stanley1999enumerative2] (not read; unverified);
[M. Kauers and P. Paule, *The Concrete Tetrahedron*
(§7.3)][kauers2011concrete] (not read; unverified). -/
theorem_wanted isDFiniteOfOrder_of_isAlgebraic {K : Type*} [Field K] [CharZero K]
    {y : K⟦X⟧} {d : ℕ} (hd : 1 ≤ d)
    (hy : ∃ P : Polynomial K[X], Irreducible P ∧ P.natDegree = d ∧ Polynomial.aeval y P = 0) :
    IsDFiniteOfOrder y d

end PowerSeries
