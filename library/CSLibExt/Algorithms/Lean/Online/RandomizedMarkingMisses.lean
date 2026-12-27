/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.RandomizedMarkingPaging

/-!
# Expected misses of randomized marking paging

`Cslib.Algorithms.Lean.Online.RandomizedMarkingPaging.expectedMisses s σ` is the expected number
of misses of the randomized marking algorithm of `randomizedMarkStep` on the request sequence `σ`,
started from the marking state `s`. It is defined by recursion on `σ`, with one equation lemma per
case (`expectedMisses_nil`, `expectedMisses_cons`).

The algorithm is given by the per-step distribution `randomizedMarkStep`, not as a family of
deterministic strategies indexed by seeds (`CompetitiveFramework.RandStrategy`), which would need a
seed space recording all future coin flips. Its expected cost is therefore defined directly, and a
competitive bound for it compares this expected cost with the offline optimum without going through
`CompetitiveFramework.RandCompetitive`. Against an oblivious adversary, which fixes the requests
before any coin is flipped, the two descriptions give the same expected cost; this is not proved
here.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Online.RandomizedMarkingPaging

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.MarkingPaging
open scoped ENNReal

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- **Expected number of misses of the randomized marking algorithm.** Consider paging with a fast
memory of $k$ pages. A state $s$ of the randomized marking algorithm consists of the pages in fast
memory, at most $k$ distinct ones, and the marked pages among them. In state $s$ the algorithm
serves a request for a page $p$ as follows. If $p$ is in fast memory, the request is a hit and $p$
is marked. Otherwise the request is a miss: if fast memory holds fewer than $k$ pages, $p$ is loaded
and marked; if $k = 0$, the state does not change; and if fast memory is full and $k \ge 1$, then
all marks are erased in case every page in fast memory is marked, a page chosen uniformly at random
among the unmarked pages in fast memory is evicted, and $p$ is loaded and marked. Let
$\mu_{s, p}$ be the resulting joint distribution of the cache event $e$, a hit or a miss, and the
next state $s'$, and let $m(e)$ be $1$ if $e$ is a miss and $0$ if it is a hit. For a finite
request sequence $\sigma$, the expected number of misses $E(s, \sigma) \in [0, \infty]$ of the
algorithm on $\sigma$ from state $s$ is defined by recursion on $\sigma$:

$$
E(s, \varepsilon) = 0, \qquad
E(s, p\,\sigma) = \sum_{(e, s')} \mu_{s, p}(e, s')\,\bigl(m(e) + E(s', \sigma)\bigr),
$$

where $\varepsilon$ is the empty sequence, $p\,\sigma$ is the sequence that starts with the request
$p$ and continues with $\sigma$, and the sum runs over all pairs of a cache event and a state.

The recursive form of this expectation is introduced here.

Source: as defined on the repository page
[The randomized marking algorithm and the harmonic lower bound for paging](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/ComputerScience/online-algorithms/competitive-paging/randomized-marking-algorithm-and-the-harmonic-lower-bound.md),
which credits [A. Fiat, R. M. Karp, M. Luby, L. A. McGeoch, D. D. Sleator and N. E. Young,
*Competitive paging algorithms* (Section 3 (the marking algorithm))][fiat1991competitive] (not
read; unverified). -/
noncomputable def expectedMisses : MarkState α k → List α → ℝ≥0∞
  | _, [] => 0
  | s, p :: σ => ∑' o, randomizedMarkStep s p o *
      ((if o.1.isMiss then 1 else 0) + expectedMisses o.2 σ)

theorem expectedMisses_nil (s : MarkState α k) : expectedMisses s [] = 0 := by
  rw [expectedMisses]

theorem expectedMisses_cons (s : MarkState α k) (p : α) (σ : List α) :
    expectedMisses s (p :: σ) = ∑' o, randomizedMarkStep s p o *
      ((if o.1.isMiss then 1 else 0) + expectedMisses o.2 σ) := by
  rw [expectedMisses]

end Cslib.Algorithms.Lean.Online.RandomizedMarkingPaging
