/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.PackedMemoryArrayCost
public import CSLibExt.Algorithms.Lean.Greedy.IdealCache

/-!
# Amortized cost of packed memory arrays

The target includes existence of initial layouts and the ability to extend *every* prefix.
A bound conditional only on a successful run would not say that arbitrary updates are supported.
`Run` accumulates a single trace; changing the line size does not change the execution.
-/

namespace Cslib.Algorithms.Lean.PackedMemoryArray

/-- **Amortized cost of packed memory arrays.** For any space factor $c>1$, one cache-independent
scheme and positive constant $C$ work for every linearly ordered key type. Any sorted list,
including the empty list and lists with repeats, can be built at any base address. At every
reachable state with $N$ elements there are at most $cN$ slots; the arrays have $\Theta(N)$ slots
and segments of $\Theta(\log N)$ slots. Up to a fixed cutoff use a single segment of $N$ slots;
above it the tree has positive height and the root is within both density thresholds.

Every insertion and every deletion of a present key has a location, and every such location
admits a step. Given the segment, insert locally if possible. Otherwise redistribute the nearest
in-threshold ancestor **before** inserting in the resulting layout. Remove from the leaf before
testing for underflow; if it underflows, redistribute the nearest ancestor now within threshold.
Rebuild on a constant-factor change from the last build, or when either population is small,
incorporating the update in the copy. Leaf removal writes the survivors back evenly.

For every finite run of $m$ updates from any fresh build, let $Q$ be the sum of
$\lfloor\log_2(N+2)\rfloor^2$ over the populations just before each update. There are at most
$CQ$ element moves, counting both passes of a redistribution, placement or removal and all
rebuilding. On every ideal cache holding at least two lines of $L$ words, the whole update trace
from cold incurs at most $C(m+\lfloor Q/L\rfloor)$ misses. On any ideal cache, scanning a slot
interval containing $K$ consecutive elements, gaps included, costs at most
$C(1+\lfloor K/L\rfloor)$ misses in addition to the cold cost of any preceding search trace.

Source: [M. A. Bender, E. D. Demaine and M. Farach-Colton, *Cache-Oblivious B-Trees*
(§1.1, p. 2; §2.3, Theorem 2.5 and analysis, pp. 8–10;
§3, p. 10 of the authors' copy)][bender2005cacheoblivious]. The paper assumes a sufficiently
large constant number of lines. It does not specify the two-line minimum for the two scan cursors,
the exact traces, the implementation of leaf removal, the rounding or the small-size rules used
here. -/
theorem_wanted amortizedCost (c : ℝ) (hc : 1 < c) :
    ∃ (P : Scheme) (C : ℕ), 0 < C ∧ ∀ (α : Type*) [ord : LinearOrder α],
      (∀ (xs : List α), xs.SortedLE → ∀ b : ℕ, ∃ A : State α P,
        A.Fresh ∧ A.base = b ∧ A.data.elements = xs) ∧
      IsThetaSized (fun A : {A : State α P // ∃ ops u q, Run A ops u q} => A.val.data) ∧
      ∀ (A : State α P) ops u q, Run A ops u q →
        let n := A.data.elements.length
        let s := P.width A.epoch
        let h := P.height A.epoch
        ((s * 2 ^ h : ℕ) : ℝ) ≤ c * n ∧
        (n ≤ P.cutoff → s = n ∧ h = 0) ∧
        (P.cutoff < n → 0 < h ∧ WithinThresholds P.thresholds s h 0 n) ∧
        (∀ x : α, ∃ j, Located A.data (.insert x) j) ∧
        (∀ x ∈ A.data.elements, ∃ j, Located A.data (.delete x) j) ∧
        (∀ op j, Located A.data op j → ∃ B v, Step A op j B v) ∧
        u.moves ≤ C * q ∧
        ∀ cache : IdealCache.Config,
          (2 ≤ cache.lineCapacity →
            cache.cacheMisses u.accesses ≤ C * (ops.length + q / cache.lineWords)) ∧
          ∀ (search : List ℕ) (i r : ℕ), i + r ≤ s * 2 ^ h →
            let k := A.data.occupancy (Finset.Ico i (i + r))
            cache.cacheMisses (search ++ List.range' (A.base + i) r) ≤
              cache.cacheMisses search + C * (1 + k / cache.lineWords)

end Cslib.Algorithms.Lean.PackedMemoryArray
