/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.Norm.Defs

/-! # The Hasse coefficient over a finite field -/

open scoped Polynomial

namespace Polynomial

/-- **Prime-power Hasse coefficient recurrence and norm.** Let $K$ be a finite field of odd prime
characteristic $p$ with $q = p^r$ elements, where $r \ge 1$. Fix a polynomial $f \in K[X]$ of degree
at most three, and write $A_m$ for the coefficient of $X^{m-1}$ in $f^{(m-1)/2}$ for $m \ge 1$.
The identities attributed to Silverman are $A_{p^{s+1}} = A_{p^s} A_p^{p^s}$ for every $s \ge 1$
and $A_q = \operatorname{Nm}_{K/\mathbb F_p}(A_p)$, with the norm viewed in $K$ via the prime-field
embedding.

Source: [J. H. Silverman, *The Arithmetic of Elliptic Curves* (Theorem V.4.1(a), proof,
pp. 149–150)][silverman2009arithmetic] (not read; unverified). -/
theorem_wanted hasseCoefficient_extension_norm {p r : ℕ} {K : Type*}
    [Field K] [Fintype K] [CharP K p] [Fact p.Prime] (hp : Odd p) (hr : 1 ≤ r)
    (hq : Fintype.card K = p ^ r) (f : K[X]) (hf : f.natDegree ≤ 3) :
    letI := ZMod.algebra K p
    let A (m : ℕ) := (f ^ ((m - 1) / 2)).coeff (m - 1)
    (∀ s : ℕ, 1 ≤ s → A (p ^ (s + 1)) = A (p ^ s) * A p ^ (p ^ s)) ∧
      A (p ^ r) = algebraMap (ZMod p) K (Algebra.norm (ZMod p) (A p))

end Polynomial
