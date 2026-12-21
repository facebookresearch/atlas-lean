/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.LiminfLimsup

/-!
# Conjecture that the bounded prime-gap exponent $C_{88b}$ equals zero

Records the conjecture $C_{88b} = \limsup_{m \to \infty} (\log H_m) / m = 0$ for the
$m$-th prime gap liminf $H_m = \liminf_{n \to \infty} (p_{n+m} - p_n)$ (optimization
constant `88b`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeGapManyExponentWanted

/-- **Liminf of gaps between primes $m$ apart.** Let $p_0 < p_1 < p_2 < \cdots$ be the primes in
increasing order (`Nat.nth Nat.Prime`). For a natural number $m$, `multiPrimeGapLiminf m` is
$H_m = \liminf_{n \to \infty} (p_{n+m} - p_n)$, taken in $\mathbb{N} \cup \{\infty\}$
(`WithTop ℕ`) so that finiteness is not assumed by the definition. -/
noncomputable def multiPrimeGapLiminf (m : ℕ) : WithTop ℕ :=
  Filter.liminf
    (fun n : ℕ => ((Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n : ℕ) : WithTop ℕ))
    Filter.atTop

/-- **Sub-exponential growth conjecture for bounded gaps between many primes.** For every
$\varepsilon > 0$ there exists $C > 0$ such that for every integer $m \ge 1$, the $m$-th prime
gap liminf $H_m = \liminf_{n \to \infty} (p_{n+m} - p_n)$ (embedded into $[0, \infty]$ via
`ENat.toENNReal` so `⊤` cannot satisfy any finite bound) satisfies
$H_m \le C \exp(\varepsilon m)$.

Because $H_m \ge 2$ for every $m \ge 1$ classically, this bound for all $\varepsilon > 0$ is
equivalent to $C_{88b} = \limsup_{m \to \infty} (\log H_m) / m = 0$ (as predicted by the
prime $k$-tuples conjecture, which expects $H_m \asymp m \log m$). As of 13 December 2026,
*Optimization Constants in Mathematics* (constant 88b, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records unconditional upper bounds
$4$ (Maynard, 2015), $4 - 28/157 \approx 3.821656\ldots$ (Polymath8b, 2014), $3.815$ (Baker and
Irving, 2017), and $3.8075$ (Stadlmann, 2025), while $C_{88b} = 0$ remains open; this
`theorem_wanted` target neither proves nor assumes it.

Source: D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many
primes*, Res. Math. Sci. **1** (2014), Art. 12, https://doi.org/10.1186/s40687-014-0012-7;
J. Maynard, *Small gaps between primes*, Ann. of Math. **181**(1) (2015), 383–413,
https://doi.org/10.4007/annals.2015.181.1.7; R. C. Baker and A. J. Irving, *Bounded intervals
containing many primes*, Math. Z. **286**(3–4) (2017), 821–841,
https://doi.org/10.1007/s00209-016-1786-7; J. Stadlmann, *On primes in arithmetic progressions and
bounded gaps between many primes*, Adv. Math. **468** (2025), 110190,
https://doi.org/10.1016/j.aim.2025.110190; D. Davis, P. Ivanisvili, T. Tao and contributors,
*Optimization Constants in Mathematics* (2026), constant 88b at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/88b.md. -/
public theorem_wanted primeGapManyExponent_eq_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      ENat.toENNReal (multiPrimeGapLiminf m) ≤ ENNReal.ofReal (C * Real.exp (ε * (m : ℝ)))

end MathlibExt.NumberTheory.PrimeGapManyExponentWanted
