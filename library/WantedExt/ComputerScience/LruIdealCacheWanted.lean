/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Greedy.CacheOblivious
public import CSLibExt.Algorithms.Lean.Online.Paging
public import Batteries.Util.ProofWanted

/-!
# LRU simulates the ideal cache up to a factor of two

A fully associative cache of twice the size with least-recently-used replacement misses at most
twice as often as the ideal cache, both starting empty, so regular cache-miss bounds of the
ideal-cache model hold for LRU caches up to constant factors. Misses are counted with the
existing `IdealCache.Config.cacheMisses` (the factor-two bound), `IdealCache.Config.executionCosts`
(the regularity consequence) and `Online.Paging.lruMisses`; the LRU cache holds `2 * Z / L` lines
of `L` words.
-/

namespace Cslib.Algorithms.Lean.IdealCache

open Asymptotics Filter

/-- **LRU simulates the ideal cache up to a factor of two.** Let `C` be an ideal cache of
`Z = C.cacheWords` words with lines of `L = C.lineWords` words and optimal replacement, and let
`steps` be a completed execution incurring `Q = C.cacheMisses (steps.flatMap RAMStepAccesses.words)`
misses on `C` (the miss component of `C.executionCosts steps`). On a fully associative cache of
`2 * Z` words with lines of `L` words and LRU replacement, both caches starting empty, the same
execution incurs at most `2 * Q` misses. Consequently, let `C` and `C'` be ideal caches of `Z` and
`2 * Z` words with the same lines and let `run n` be a completed execution for each `n`: if the
miss counts `Q(n; Z, L) = (C.executionCosts (run n)).2` satisfy the regularity condition
`Q(n; Z, L) = O(Q(n; 2 * Z, L))` as `n → ∞`, the LRU misses on `C'` are `O(Q(n; 2 * Z, L))`, so
cache-miss bounds that satisfy the regularity condition hold for LRU caches up to constant
factors. How a run is chosen for each `n` (for example, a worst case) is left to the caller.

Source: as stated on the repository page `lru-simulates-the-ideal-cache-up-to-a-factor-of.md` in
`graph/roadmap/ComputerScience/memory-hierarchy-algorithms/cache-oblivious-algorithms/`, which
credits D. D. Sleator and R. E. Tarjan, *Amortized efficiency of list update and paging rules*,
Communications of the ACM 28(2):202–208, 1985 (not read; unverified) and
[M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran,
*Cache-Oblivious Algorithms*][frigo1999cacheoblivious] (not read; unverified). -/
theorem_wanted lruMisses_le_two_mul_cacheMisses :
    (∀ (C : Config) (steps : List RAMStepAccesses),
      Online.Paging.lruMisses (2 * C.cacheWords / C.lineWords) []
          (C.lineRequests (steps.flatMap RAMStepAccesses.words)) ≤
        2 * C.cacheMisses (steps.flatMap RAMStepAccesses.words)) ∧
    ∀ (C C' : Config), C'.cacheWords = 2 * C.cacheWords → C'.lineWords = C.lineWords →
      ∀ run : ℕ → List RAMStepAccesses,
        (fun n => ((C.executionCosts (run n)).2 : ℝ)) =O[atTop]
            (fun n => ((C'.executionCosts (run n)).2 : ℝ)) →
          (fun n => (Online.Paging.lruMisses C'.lineCapacity []
              (C'.lineRequests ((run n).flatMap RAMStepAccesses.words)) : ℝ)) =O[atTop]
            (fun n => ((C'.executionCosts (run n)).2 : ℝ))

end Cslib.Algorithms.Lean.IdealCache
