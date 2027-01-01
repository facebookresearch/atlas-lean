/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial stability under iteration

Iterating `f.comp` from `X` keeps the iterates in the polynomial ring, rather than
identifying polynomials that induce the same function on the finite field.
-/

@[expose] public section

namespace Polynomial

/-- Let $K$ be a finite field and $f \in K[X]$. Put $f^{\circ 0} = X$ and
$f^{\circ(n+1)} = f \circ f^{\circ n}$ for $n \in \mathbb{N}$. We call $f$ **stable under
iteration** if $f^{\circ n}$ is irreducible in $K[X]$ for every integer $n \ge 1$.

Source: [A. Ostafe and I. E. Shparlinski, *On the length of critical orbits of stable quadratic
polynomials*, Proc. Amer. Math. Soc. 138 (2010), 2653–2656 (arXiv:0909.3972v3, §1, p. 1)
(not read; unverified)][ostafe2010critical]. -/
def IsStableUnderIteration {K : Type*} [Field K] [Finite K] (f : K[X]) : Prop :=
  ∀ n : ℕ, 1 ≤ n → Irreducible (f.comp^[n] X)

end Polynomial
