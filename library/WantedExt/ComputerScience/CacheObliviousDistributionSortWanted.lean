/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Greedy.CacheOblivious
public import CSLibExt.Algorithms.Lean.Greedy.CacheObliviousDistributionSort
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Cache-oblivious distribution sort

The target asks for one RAM program for all lists of natural-number words and all ideal caches
with `0 < L ≤ Z`. Work counts instructions. Only the miss bound requires `Z = Ω(L²)`. The
recursive calls, transfers, median values and final layout are observed in the same run
that supplies both costs.
-/

namespace Cslib.Algorithms.Lean.IdealCache

open Cslib.Decidability DistributionSort Filter
open scoped Asymptotics

/-- **Cache-oblivious distribution sort.** One fixed RAM program, labelling of its program
counters and constant base-case cutoff suffice for every list of `n` natural-number keys,
including repetitions and the empty list. On every ideal cache of `Z` words with lines of `L`
words, `0 < L ≤ Z`, it completes with the same step trace, returning in the accumulator the
address of a contiguous sorted permutation of the input.

Above the cutoff it recursively sorts contiguous runs, with both their count and their lengths
rounded up or down from `√n`. Starting with one empty bucket, recursive distribution copies
keys from the fronts of the runs into buckets ordered relative to one another. On exceeding
`⌊2√n⌋` keys a bucket splits at the observed median. Each resulting bucket has a recursive
sort call. The concatenation of the buckets' sorted key lists in bucket order must equal the
sorted key list of the parent block. Separately, at return the parent block's word range must
hold that sorted list. No particular method of writing it is required. At or below the cutoff
there are no inner labelled events. `SortCall` checks the call tree against all labelled steps.

Work is $O(n\lg n)$ uniformly as the input length grows. Along any filter, for any family of
inputs and caches satisfying the tall-cache condition $Z = \Omega(L^2)$, cold misses are
$O(1+(n/L)(1+\log_Z n))$. The ratio is real. For a one-word cache the logarithm uses base two;
for zero keys the term multiplied by `n` contributes zero. The bounds and algorithm follow the
ATLAS page *Cache-oblivious distribution sort*. The endpoint extension, integer rounding and
RAM observation protocol are conventions of this formulation.

Source: [M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*
(§5, algorithm, Lemmas 9 and 10 and Theorem 11)][frigo1999cacheoblivious] (not read; unverified). -/
theorem_wanted cacheObliviousDistributionSort :
    ∃ (p : List RAMInstr) (label : ℕ → Option Mark) (cutoff : ℕ)
      (steps : List ℕ → List RAMStepAccesses),
      (∀ xs : List ℕ,
        let k := (steps xs).length
        let out := ramExecN p k (ramInit (xs.length :: xs))
        let a : Block := ⟨out.acc, xs⟩
        (∀ C : Config, (CacheAlgorithm.oblivious p).trace C xs k = some (steps xs)) ∧
        SortCall p cutoff a (observations p label xs k) ∧ Layout out [a.sorted]) ∧
      ((fun xs => ((steps xs).length : ℝ)) =O[comap List.length atTop]
        fun xs => (xs.length : ℝ) * Real.logb 2 xs.length) ∧
      ∀ (ι : Type*) (l : Filter ι) (C : ι → Config) (input : ι → List ℕ), TallCache l C →
        (fun i => (((C i).executionCosts (steps (input i))).2 : ℝ)) =O[l] fun i =>
          let n : ℝ := (input i).length
          1 + n / (C i).lineWords * (1 + Real.logb (max 2 (C i).cacheWords) n)

end Cslib.Algorithms.Lean.IdealCache
