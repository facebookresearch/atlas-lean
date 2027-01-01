/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SuccinctRank
public import CSLibExt.Algorithms.Lean.DataStructures.SuccinctRankSelect
public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Constant-time rank and select on the word RAM: wanted result

A bit vector of length `n`, kept in memory as it is, supports rank and select queries in constant
time on a word RAM once `o(n)` further bits are stored beside it. Words have `Θ(log n)` bits, enough
to hold the number `n`.

* `exists_succinct_rank_select`: the target statement. Its queries are answered in the sense of
  `AnswersWithin` in `CSLibExt.Algorithms.Lean.DataStructures.SuccinctRankSelect`.

Rank and select are `rank` and `IsSelectAnswer` of
`CSLibExt.Algorithms.Lean.DataStructures.SuccinctRank`, whose cell-probe structures charge only
memory probes. Here every instruction of `CSLibExt.Computability.Machines.WordRAM` is charged.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SuccinctRankSelect

open Asymptotics Filter
open Cslib.Algorithms.Lean.CellProbe.SuccinctRank (rank IsSelectAnswer)
open Cslib.Computability.Machines.WordRAM (Instruction)

/-- **Succinct rank and select.** Let the word size $w(n)$ satisfy $w(n) = \Theta(\log n)$ as
$n \to \infty$. Then there are two word-RAM programs, one for rank and one for select, a time bound
$T$, natural numbers $S(n)$ and $a(n)$ for each $n$, and for each bit vector $B$ of length $n$ a
memory of $S(n)$ cells of $w(n)$ bits each, with the following properties.

The memory has $o(n)$ bits more than $B$: $S(n)\,w(n) - n = o(n)$ as $n \to \infty$. For every $n$
with $n < 2^{w(n)}$, so that each of the numbers $0, \dots, n$ is a word, all cells have word
addresses, $S(n) \le 2^{w(n)}$, and for every bit vector $B$ of length $n$:

- $B$ itself is stored in consecutive cells from address $a(n)$ on, $w(n)$ bits to a cell with the
  least significant bit first: for $0 \le i < n$, the bit of $B$ with index $i$ is bit
  $i \bmod w(n)$ of cell $a(n) + \lfloor i / w(n) \rfloor$.
- For every $i$ with $0 \le i \le n$, the rank program answers $i$ within $T$ steps with
  $\mathrm{rank}(i)$, the number of ones among the first $i$ bits of $B$.
- For every $j$ with $1 \le j \le \mathrm{rank}(n)$, the select program answers $j$ within $T$ steps
  with $\mathrm{select}(j)$, the position of the $j$-th one of $B$. Positions run from $1$ to $n$,
  so this is the $k$ with $\mathrm{rank}(k - 1) < j \le \mathrm{rank}(k)$.

The two programs and $T$ may depend on the function $w$ but not on $n$, $B$ or the query, which is
the $O(1)$ query time. A query leaves the memory as it was (`AnswersWithin`). Registers are not
counted in the space, and nothing is said about the time to build the memory. At a length
$n \ge 2^{w(n)}$, where the argument $n$ is not a word, nothing is claimed about the contents of the
memory or the queries.

Sources:
- G. Jacobson, "Space-efficient static trees and graphs", *Proceedings of the 30th IEEE FOCS*,
  1989 (not read; unverified).
- D. R. Clark, *Compact Pat Trees*, PhD thesis, University of Waterloo, 1996 (not read; unverified).
- E. Demaine, *Advanced Data Structures*, MIT 6.851 lecture notes, Spring 2012
  (not read; unverified).
- Wikipedia, "Succinct data structure", <https://en.wikipedia.org/wiki/Succinct_data_structure>,
  section "Succinct indexable dictionaries" (read 30 December 2026): the bit array and $o(n)$
  further bits, with rank and select in constant time. Its rank also counts the bit at the
  queried index.

The instruction set, the memory layout and the register convention are fixed here. -/
theorem_wanted exists_succinct_rank_select (w : ℕ → ℕ)
    (hw : (fun n => (w n : ℝ)) =Θ[atTop] fun n => Real.log n) :
    ∃ (rankProgram selectProgram : List Instruction) (T : ℕ) (S a : ℕ → ℕ)
      (M : (n : ℕ) → (Fin n → Bool) → Fin (S n) → BitVec (w n)),
      ((fun n => (S n * w n : ℝ) - n) =o[atTop] fun n => (n : ℝ)) ∧
      ∀ n, n < 2 ^ w n → S n ≤ 2 ^ w n ∧ ∀ B : Fin n → Bool,
        (∀ i : Fin n, ∃ h : a n + i / w n < S n,
          (M n B ⟨a n + i / w n, h⟩).getLsbD (i % w n) = B i) ∧
        (∀ i ≤ n, AnswersWithin rankProgram T (M n B) i (rank B i)) ∧
        ∀ j k, IsSelectAnswer B j k → AnswersWithin selectProgram T (M n B) j k

end Cslib.Algorithms.Lean.SuccinctRankSelect
