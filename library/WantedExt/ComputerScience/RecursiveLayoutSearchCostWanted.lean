/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.ExternalMemory.VanEmdeBoasLayout
public import CSLibExt.Algorithms.Lean.Greedy.IdealCache
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Batteries.Util.ProofWanted

/-!
# Root-to-leaf paths in the recursive layout touch `O(1 + log_L N)` lines

A complete binary tree on `N` nodes stored in the van Emde Boas layout
(`VanEmdeBoasLayout.vanEmdeBoasLayout`), one word per node from a base address `b`, is searched
along a root-to-leaf path. For every line length `L ≥ 2` the path touches at most
`4 * ⌈log_L N⌉ + O(1)` lines of `L` words, so a search costs `O(1 + log_L N)` misses of the
ideal cache (`IdealCache.Config.cacheMisses`) for every `L` at once; the additive `1` is needed.
The nodes of the path to a leaf `q` are the prefixes `q.take k`, read in order of depth, and
their positions are their indices in the layout array.
-/

universe u

namespace Cslib.Algorithms.Lean.VanEmdeBoasLayout

/-- **Root-to-leaf paths in the recursive layout touch `O(1 + log_L N)` lines.** Let `t` be a
complete binary tree on `N = (nodePaths t).length` nodes stored in the van Emde Boas layout, one
word per node from a base address `b`, and let a search read the nodes `q.take k` of the path to
a leaf `q` in order, `k < t.height`. Then:

* there is a constant `c` such that for every line length `L ≥ 2` and every `b`, the path
  touches at most `4 * ⌈log_L N⌉ + c` lines of `L` words (`⌈log_L N⌉ = Nat.clog L N`);
* hence there is a constant `c` such that for every ideal cache `C` with lines of
  `L = C.lineWords ≥ 2` words, starting empty, the search costs at most `c * (1 + log_L N)`
  misses, for every `L` simultaneously;
* the additive `1` cannot be dropped: if `L > N`, the first, cold read of the root is already a
  miss while `log_L N < 1`;
* for `L = N ^ N` with `N ≥ 2`, `log_L N = 1 / N`.

Source: as stated on the repository page `recursive-layout-search-cost.md` in the folder
`cache-oblivious-search-trees-and-layouts` of
`graph/roadmap/ComputerScience/memory-hierarchy-algorithms/`, which credits Harald Prokop,
*Cache-Oblivious Algorithms*, Master's thesis, Massachusetts Institute of Technology (1999)
(not read; unverified) and [M. A. Bender, E. D. Demaine and M. Farach-Colton,
*Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005); FOCS (2000),
Lemma 2.2][bender2005cacheoblivious] (not read; unverified). -/
theorem_wanted rootToLeaf_lines_le_clog :
    (∃ c : ℕ, ∀ {α : Type u} (t : BinaryTree α), IsComplete t →
      ∀ q ∈ nodePaths t, q.length + 1 = t.height → ∀ L b : ℕ, 2 ≤ L →
        ((List.range t.height).map fun k =>
            (b + ((vanEmdeBoasLayout α).1 t).toList.idxOf (q.take k)) / L).toFinset.card ≤
          4 * Nat.clog L (nodePaths t).length + c) ∧
    (∃ c : ℝ, ∀ {α : Type u} (t : BinaryTree α), IsComplete t →
      ∀ q ∈ nodePaths t, q.length + 1 = t.height → ∀ (C : IdealCache.Config) (b : ℕ),
        2 ≤ C.lineWords →
          (C.cacheMisses ((List.range t.height).map fun k =>
              b + ((vanEmdeBoasLayout α).1 t).toList.idxOf (q.take k)) : ℝ) ≤
            c * (1 + Real.logb C.lineWords (nodePaths t).length)) ∧
    (∀ {α : Type u} (t : BinaryTree α), IsComplete t →
      ∀ q ∈ nodePaths t, q.length + 1 = t.height → ∀ (C : IdealCache.Config) (b : ℕ),
        (nodePaths t).length < C.lineWords →
          1 ≤ C.cacheMisses ((List.range t.height).map fun k =>
              b + ((vanEmdeBoasLayout α).1 t).toList.idxOf (q.take k)) ∧
            Real.logb C.lineWords (nodePaths t).length < 1) ∧
    ∀ N : ℕ, 2 ≤ N → Real.logb ((N : ℝ) ^ N) N = 1 / N

end Cslib.Algorithms.Lean.VanEmdeBoasLayout
