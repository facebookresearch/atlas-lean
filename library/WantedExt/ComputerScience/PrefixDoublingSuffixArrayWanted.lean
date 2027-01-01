/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
public import CSLibExt.Algorithms.Lean.Sort.Counting
public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Log

/-!
# Prefix doubling on the word RAM

For a text of length $n \ge 1$ over $\{0,\ldots,n\}$ whose last symbol is strictly smaller
than all earlier symbols, the target asks for a single program computing the suffix array.
Round boundaries are instruction counts in that program's execution, not costs assigned to
list operations in the specification.
-/

namespace Cslib.Algorithms.Lean.SuffixArray

open Cslib.Computability.Machines.WordRAM

/-- **Suffix-array construction by prefix doubling.** One finite word-RAM program works for
every $n \ge 1$ and every text $T$ of length $n$ over $\{0,\ldots,n\}$ whose final symbol is
strictly smaller than each preceding symbol. The input is $n$ followed by the $n$ symbols,
one word each. The cell count and word width depend only on the input length, and the width
is logarithmically bounded. The program halts with the zero-based suffix array of $T$ in its
first $n$ cells.

Write $L = \lceil\log_2 n\rceil$. The run consists of rounds $0,\ldots,L$, each taking between
one and $Cn$ instructions for a uniform constant $C$. The total is at most $Cn(L+1)$, hence
$O(n\log n)$, with one round even for $n=1$. After round $k$ the first $n$ cells list the
positions in lexicographic order of the length-$2^k$ blocks read cyclically from them. The
next $n$ cells give, by position, the number of distinct strictly smaller blocks of that length.

Round zero stably counting-sorts $0,\ldots,n-1$ by symbol. To pass from round $k$ to round
$k+1$, shift each position in the current order back by $2^k$ modulo $n$ and stably
counting-sort the shifted list by the current ranks. These equalities specify the round
outputs; the instruction bound counts the entire run, including initialization and rank
computation. The length header and the two memory blocks are layout conventions here.

Source: ATLAS, *Suffix-array construction by prefix doubling* (statement and proof sketch),
crediting cp-algorithms, *Suffix array* (section $O(n \log n)$ approach) (not read; unverified). -/
theorem_wanted suffixArray_prefix_doubling :
    ∃ (program : List Instruction) (w S : ℕ → ℕ) (C : ℕ),
      FineGrainedWidth w ∧
      ∀ (n : ℕ) (hn : 0 < n) (T : Fin n → Fin (n + 1)),
        let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        (∀ i, i ≠ last → T last < T i) →
        let input : Fin (n + 1) → BitVec (w (n + 1)) :=
          Fin.cons (BitVec.ofNat _ n) (fun i => BitVec.ofNat _ (T i).val)
        let L := Nat.clog 2 n
        let block := fun (k : ℕ) (i : Fin n) =>
          List.ofFn fun j : Fin (2 ^ k) => T ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩
        ∃ (time : ℕ → ℕ) (run : ℕ → State (w (n + 1)) (S (n + 1)))
            (order : ℕ → Equiv.Perm (Fin n)) (rank : ℕ → Fin n → Fin n)
            (space : n + n ≤ S (n + 1)),
          time 0 = 0 ∧ time (L + 1) ≤ C * n * (L + 1) ∧
          RunsIn program w S input (time (L + 1)) (run (time (L + 1))) ∧
          run 0 = ⟨0, fun _ => 0, fun a =>
            if h : a.val < n + 1 then input ⟨a.val, h⟩ else 0⟩ ∧
          (∀ t < time (L + 1),
            (program[(run t).pc]?.bind fun op => step op (run t)) = some (run (t + 1))) ∧
          (∀ k ≤ L,
            let mem := (run (time (k + 1))).mem
            time k < time (k + 1) ∧ time (k + 1) ≤ time k + C * n ∧
            Monotone (fun r => block k (order k r)) ∧
            ∀ i : Fin n,
              (mem ((i.castAdd n).castLE space)).toNat = (order k i).val ∧
              (mem ((i.natAdd n).castLE space)).toNat = (rank k i).val ∧
              (rank k i).val =
                ((List.ofFn (block k)).dedup.filter fun b => decide (b < block k i)).length) ∧
          List.ofFn (order 0) = (TimeM.countingSort T (List.finRange n).toArray).ret.toList ∧
          (∀ k < L,
            let offset : Fin n := ⟨2 ^ k % n, Nat.mod_lt _ hn⟩
            let shifted := List.ofFn fun r => order k r - offset
            List.ofFn (order (k + 1)) = (TimeM.countingSort (rank k) shifted.toArray).ret.toList) ∧
          (List.ofFn (order L)).map Fin.val = suffixArray (List.ofFn T)

end Cslib.Algorithms.Lean.SuffixArray
