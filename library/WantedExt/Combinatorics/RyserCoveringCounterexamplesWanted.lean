/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/RyserCovering.lean` (openai/math,
https://github.com/openai/math), revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs

/-! # Fixed-prime counterexamples to Ryser's covering conjecture

The vertices are numbered by `Fin m` and a part map assigns each vertex its part. Each edge
contains exactly one vertex of each part. No condition requires the parts to have equal sizes.
-/

namespace MetaMathlibExt

/-- **Ryser counterexamples for one prime and all large prime extension degrees.** There exist
a prime $p > 5$ with $p \equiv 2 \pmod 3$ and a threshold $N$ such that for every prime
$n \ge N$ with $n > 2$, rank $r = p^n + 1$ admits a nonempty finite edge family. Each edge
contains exactly one vertex from each of the $r$ labelled parts. Distinct edges intersect;
thus the largest pairwise disjoint subfamily has size one. Some vertex cover has size $r$
and every vertex cover has size at least $r$, violating Ryser's bound $\tau \le (r-1)\nu$.

Source: OpenAI, *A counterexample to Ryser's covering conjecture*, September 23, 2026,
Theorem 1.1, p. 2, specialized to one sufficiently large prime characteristic and prime
extension degrees greater than two. The finite witness follows the pinned
[comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RyserCovering.lean#L15-L54). -/
public theorem_wanted ryser_counterexample_fixed_prime :
    ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p % 3 = 2 ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n.Prime → 2 < n →
        let r := p ^ n + 1
        ∃ (m : ℕ) (H : Finset (Finset (Fin m))) (part : Fin m → Fin r),
          let Covers := fun C : Finset (Fin m) => ∀ e ∈ H, ∃ v ∈ C, v ∈ e
          H.Nonempty ∧
            (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) ∧
            (∀ e ∈ H, ∀ f ∈ H, e ≠ f → ∃ v ∈ e, v ∈ f) ∧
            (∃ C, Covers C ∧ C.card = r) ∧ ∀ C, Covers C → r ≤ C.card

end MetaMathlibExt
