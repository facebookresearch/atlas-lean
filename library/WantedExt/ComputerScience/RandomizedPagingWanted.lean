/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Online.PagingCompetitive
public import CSLibExt.Algorithms.Lean.Online.RandomizedMarkingMisses
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Competitive ratios of randomized paging

Target statements for paging with `k` cache slots against an oblivious adversary: for `k ≥ 1`,
the randomized marking algorithm is `2 H_k`-competitive
(`randomizedMarking_two_harmonic_competitive`), and for `1 ≤ k < n`, with `n` pages, no randomized
online paging algorithm is `c`-competitive for `c < H_k` (`not_randCompetitive_of_lt_harmonic`),
where `H_k` is Mathlib's `harmonic k`.
-/

public section

namespace WantedExt.ComputerScience.RandomizedPagingWanted

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.FifoPaging
  Cslib.Algorithms.Lean.Online.MarkingPaging Cslib.Algorithms.Lean.Online.RandomizedMarkingPaging
  Cslib.Algorithms.Lean.Online.CompetitiveFramework

/-- **The randomized marking algorithm is $2H_k$-competitive.** The repository page states that,
for paging with a fast memory of $k$ pages against an oblivious adversary, the marking algorithm,
in which each requested page is marked, all marks except the one on the page just requested are
erased when $k + 1$ pages are marked, and a request to a page not in fast memory evicts a page
chosen uniformly at random among the unmarked pages in fast memory, is $2H_k$-competitive, where
$H_k = 1 + \frac12 + \dots + \frac1k$: on every request sequence its expected cost is at most
$2H_k$ times the optimal offline cost, up to an additive constant. The statement below reads
this as: for $k \ge 1$, some real number $b$ satisfies

$$
E(\sigma) \le 2H_k\,\mathrm{OPT}(\sigma) + b
$$

for every finite request sequence $\sigma$, where $E(\sigma)$ is the expected number of misses of
the randomized marking algorithm on $\sigma$ and $\mathrm{OPT}(\sigma)$ is the least number of
misses of a sequence of legal cache transitions that serves the requests of $\sigma$ in order with
a fast memory of $k$ pages.

Conventions: the algorithm and the optimum start with empty fast memory and no marks; both costs
take values in $[0, \infty]$, and $b$ counts as $\max(b, 0)$; the pages form any type with
decidable equality, so the statement does not assume more than $k$ pages.

The common start with empty fast memory and the hypothesis $k \ge 1$ are introduced here.

Source: as stated on the repository page
[The randomized marking algorithm and the harmonic lower bound for paging](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/ComputerScience/online-algorithms/competitive-paging/randomized-marking-algorithm-and-the-harmonic-lower-bound.md),
which credits [A. Fiat, R. M. Karp, M. Luby, L. A. McGeoch, D. D. Sleator and N. E. Young,
*Competitive paging algorithms* (Section 3 (the marking algorithm) and Theorem
1)][fiat1991competitive] (not read; unverified). -/
theorem_wanted randomizedMarking_two_harmonic_competitive {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 0 < k) :
    ∃ b : ℝ, ∀ σ : List α,
      expectedMisses (MarkState.empty : MarkState α k) σ ≤
        ENNReal.ofReal (2 * (harmonic k : ℝ)) *
            optCost (pagingProblem k (MarkState.empty : MarkState α k).cache) σ +
          ENNReal.ofReal b

/-- **No randomized online paging algorithm is $c$-competitive for $c < H_k$.** The repository
page states that, for paging with a fast memory of $k$ pages against an oblivious adversary,
equivalently the uniform $k$-server problem on $n > k$ vertices, no randomized online paging
algorithm is $c$-competitive with $c < H_k$, for any $1 \le k \le n - 1$, where
$H_k = 1 + \frac12 + \dots + \frac1k$. The statement below reads this as: with $n$ pages and
$1 \le k \le n - 1$, for any starting content $c_0$ of the fast memory, a list of at most $k$
distinct pages, any randomized online paging algorithm $A$, any real number $c < H_k$ and any real
number $b$, $A$ is not $c$-competitive with additive constant $b$, that is, it is not the case that
$c \ge 0$, $b \ge 0$, the strategy of every seed serves every request sequence by legal cache
transitions from $c_0$, for every request sequence its number of misses is a measurable function
of the seed, and every request sequence $\sigma$ satisfies

$$
\mathbb{E}\,[\mathrm{misses}_A(\sigma)] \le c\,\mathrm{OPT}(\sigma) + b,
$$

where a randomized online paging algorithm is a probability measure on a set of seeds together
with, for each seed, a deterministic online strategy that answers each request with a cache event
determined by the requests so far, the request sequence being fixed before the seed is drawn;
$\mathbb{E}$ is the expectation over the seed, $\mathrm{misses}_A(\sigma)$ is the number of misses
of the strategy of the drawn seed on $\sigma$, and $\mathrm{OPT}(\sigma)$ is the least number of
misses of a sequence of legal cache transitions that serves the requests of $\sigma$ in order from
$c_0$.

Conventions: the pages form a finite type with $n$ elements; a cache event is a hit or a miss,
possibly with an evicted page; the expectation and the optimum take values in $[0, \infty]$.

The common starting content $c_0$ of the algorithm and the optimum is introduced here.

Source: as stated on the repository page
[The randomized marking algorithm and the harmonic lower bound for paging](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/ComputerScience/online-algorithms/competitive-paging/randomized-marking-algorithm-and-the-harmonic-lower-bound.md),
which credits [A. Fiat, R. M. Karp, M. Luby, L. A. McGeoch, D. D. Sleator and N. E. Young,
*Competitive paging algorithms* (Section 5, Theorem 4 and Corollary 5)][fiat1991competitive] (not
read; unverified). -/
theorem_wanted not_randCompetitive_of_lt_harmonic {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    (hk : 0 < k) (hkn : k < Fintype.card α) (c₀ : LegalCache α k) {Ω : Type*}
    [MeasurableSpace Ω] (A : RandStrategy α (CacheEvent α) Ω) {c : ℝ} (hc : c < harmonic k)
    (b : ℝ) :
    ¬ RandCompetitive (pagingProblem k c₀) A c b

end WantedExt.ComputerScience.RandomizedPagingWanted
