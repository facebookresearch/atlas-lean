/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.PrimeGaps

/-!
# The Goldston–Pintz–Yıldırım bound under Elliott–Halberstam

First proof: D. A. Goldston, J. Pintz and C. Y. Yıldırım, 'Primes in tuples I',
Ann. of Math. 170 (2009), 819–862.

We deduce the bound `≤ 16` from Maynard's `≤ 12` theorem under the same hypothesis,
rather than formalising the Goldston–Pintz–Yıldırım argument.
This formalisation makes no claim of independence or priority.
-/

@[expose] public section

namespace WantedExt.NumberTheory.PrimeGapBounds

open MathlibExt.NumberTheory

/-- **Goldston–Pintz–Yıldırım bound under Elliott–Halberstam.** Let $p_0 < p_1 < p_2 < \cdots$
be the primes in increasing order. If the Elliott–Halberstam conjecture holds at every level
$\theta$ with $0 < \theta < 1$, in Polymath8b's dyadic form, then
$\liminf_{n \to \infty} (p_{n+1} - p_n) \le 16$, where the liminf is taken in
$\mathbb{N} \cup \{\infty\}$.

Source: Goldston-Pintz-Yıldırım (2009); Polymath8b v4, Theorem 1.1. -/
theorem gpyElliottHalberstamUpperBound :
  Polymath8b.ElliottHalberstam → primeGapLiminf ≤ (16 : WithTop ℕ) :=
  fun hEH => (maynardElliottHalberstamUpperBound hEH).trans (by decide)

end WantedExt.NumberTheory.PrimeGapBounds
