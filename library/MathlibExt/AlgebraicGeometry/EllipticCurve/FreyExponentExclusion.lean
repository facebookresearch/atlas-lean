/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.FLT.Basic
public import MathlibExt.AlgebraicGeometry.EllipticCurve.FreyCurve

/-!
# Excluding a fixed exponent from a Frey package

This file reproduces only the statement of `FreyPackage.p_ne_of_fermatLastTheoremFor_K`
from `anthropics/fermats-last-theorem` at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`. The proof here is independently written.
-/

/-- Let a Frey package have nonzero integers $a,b,c$ and a prime $p \ge 5$ with
$a^p+b^p=c^p$, $\gcd(a,b)=1$, $a\equiv 3\pmod 4$ and $2\mid b$. For any natural number $n$,
including zero, if $u^n+v^n=w^n$ has no solution in positive integers, then $p\ne n$.

Source: [Anthropic, *Fermat's Last Theorem in Lean 4*
(`FreyPackage.p_ne_of_fermatLastTheoremFor_K`,
`P2M/Sol/S_FreyPackage_frey_no_cofixed_small.lean`, lines 16–21)][anthropic2026fermatlean]. -/
public theorem FreyPackage.p_ne_of_fermatLastTheoremFor (P : FreyPackage) {n : ℕ}
    (hn : FermatLastTheoremFor n) : P.p ≠ n := by
  intro h
  subst n
  exact fermatLastTheoremFor_iff_int.mp hn P.a P.b P.c P.ha0 P.hb0 P.hc0 P.hFLT
