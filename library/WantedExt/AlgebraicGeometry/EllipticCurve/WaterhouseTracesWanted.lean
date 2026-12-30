/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.EllipticCurve.IsWeilNumberOfRamanujan
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.AlgebraicGeometry.EllipticCurve.WaterhouseTracesRamanujanIffNontrivialZerosReEqHalf

namespace MetaMathlibExt

@[expose] public section

/-- **Waterhouse's theorem on Frobenius traces.** Let $p$ be a prime, let $a \ge 1$, and let $F$
be a finite field with $q = p^a$ elements. An integer $\beta$ is the Frobenius trace
$q + 1 - \#E(F)$ of some elliptic curve $E$ over $F$ if and only if $\beta^2 \le 4q$ and one of
the following holds:
1. $\gcd(\beta, p) = 1$;
2. $a$ is even and $\beta = \pm 2p^{a/2}$;
3. $a$ is even, $p \not\equiv 1 \pmod 3$ and $\beta = \pm p^{a/2}$;
4. $a$ is odd, $p = 2$ or $p = 3$, and $\beta = \pm p^{(a+1)/2}$;
5. $a$ is odd, or $a$ is even and $p \not\equiv 1 \pmod 4$, and $\beta = 0$.

The paper states a one-to-one correspondence between $F$-isogeny classes of elliptic curves and
these integers; the statement above describes its image. Injectivity is Tate's isogeny theorem.

Source: Daniel Vallières, *Elliptic Curves over Finite Fields and Ramanujan
Graphs on Two Vertices*, INTEGERS 24 (2024), Article A8, Theorem 6
(`integers-2024-A8-thm-6`). -/
public theorem_wanted exists_isElliptic_frobeniusTrace_eq_iff {F : Type*} [Field F]
    [Finite F] {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hq : Nat.card F = p ^ a) (β : ℤ) :
    (∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = β) ↔
      β ^ 2 ≤ 4 * (p : ℤ) ^ a ∧
        (Int.gcd β p = 1 ∨
          (Even a ∧ (β = 2 * (p : ℤ) ^ (a / 2) ∨ β = -(2 * (p : ℤ) ^ (a / 2)))) ∨
          (Even a ∧ ¬ p ≡ 1 [MOD 3] ∧ (β = (p : ℤ) ^ (a / 2) ∨ β = -(p : ℤ) ^ (a / 2))) ∨
          (Odd a ∧ (p = 2 ∨ p = 3) ∧
            (β = (p : ℤ) ^ ((a + 1) / 2) ∨ β = -(p : ℤ) ^ ((a + 1) / 2))) ∨
          ((Odd a ∨ (Even a ∧ ¬ p ≡ 1 [MOD 4])) ∧ β = 0))

end

end MetaMathlibExt
