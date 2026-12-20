/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Greedy.CircularQueueCache
public import Batteries.Util.ProofWanted

/-!
# Amortized cache misses for circular queues

A cold fully associative cache starts with no lines. The count below is the existing
`IdealCache.Config.cacheMisses` on all the accesses, not a sum of separate cold runs for the
head and tail. The constant is independent of the line size, buffer size and alignment,
starting queue state, cache capacity, and operation sequence.
-/

namespace Cslib.Algorithms.Lean.CircularQueueCache

/-- **Circular queues cost one miss per line, amortized.** There is a uniform natural constant
`K` such that `r` legal enqueue and dequeue operations on a contiguous circular buffer cost at
most `K * (1 + r / L)` misses with cold optimal replacement, whenever at least two lines of
`L` words fit. The division is natural-number division. A trace can have consecutive misses
at a wrap; this is a bound on the total, not a minimum spacing between misses.

Source: Frigo, Leiserson, Prokop and Ramachandran, *Cache-Oblivious Algorithms*, FOCS 1999,
§4, Lemma 5. -/
theorem_wanted cacheMisses_amortized : ∃ K : ℕ, ∀ (cache : IdealCache.Config),
    2 ≤ cache.lineCapacity → ∀ (base slots : ℕ) (start : State slots) (ops : List Op)
    (xs : List ℕ), addresses base start ops = some xs →
      cache.cacheMisses xs ≤ K * (1 + ops.length / cache.lineWords)

end Cslib.Algorithms.Lean.CircularQueueCache
