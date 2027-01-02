/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray.DC3

/-!
# DC3 suffix-array construction on a word RAM

The target covers all texts over linearly ordered alphabets and every timed ordering of their
tagged letters. It separates the cost of that one sort from the linear remaining work.
-/

namespace Cslib.Algorithms.Lean.SuffixArray

open Cslib.Computability.Machines.WordRAM

universe u

/-- **Suffix-array construction by DC3.** For every text of length `n` over a linearly ordered
alphabet, including the empty text, DC3 computes the suffix array of its nonempty suffixes in
$O(n + \mathrm{sort}(\Sigma))$ time. The sort term pays once for sorting the letters tagged
with their original positions. For any such timed sort result, ties in any order, the program
receives the length, sorted positions and run-start bits. The cost of tagging, testing for
run starts, writing the input and executing the program is at most `C * (n + 1)` beyond the sort.

A single finite word-RAM program, constant `C`, memory size `S` and logarithmically bounded
word width `w` work uniformly, with $m ≤ S(m) ≤ 2^{w(m)}$ for every input length $m$. The
input must fit without truncation. The program must exhibit the one-based letter ranks in
text order, then the DC3 arrays in order, including the triple sort, the reduced text, the
arrays of recursive calls, the two orders to merge and the merge itself. That last result
must equal the suffix array and occupy the first `n` cells at halt.

Source: ATLAS, *Suffix-array construction by the DC3 algorithm* (statement and proof sketch).
Its credits are J. Kärkkäinen and P. Sanders, *Simple linear work suffix array construction*,
ICALP 2003, §2, Theorem 1 and appendix (not read; unverified); and E. Demaine, *6.851: Advanced
Data Structures*, MIT, Spring 2012, Lecture 16, revised 2017, §5 (not read; unverified).
The input layout and intermediate memory observations specify the implementation here. -/
public theorem_wanted dc3_suffixArray :
    ∃ (program : List Instruction) (w S : ℕ → ℕ) (C : ℕ), FineGrainedWidth w ∧
      ∀ (α : Type u) [ord : LinearOrder α] (text : List α)
          (sorted : TimeM ℕ (DC3.LetterOrder text)),
        let input := DC3.letterInput sorted
        let ranks := (DC3.rankTable text.length sorted.ret.val).1.toList
        let result := DC3.build ranks
        result.1 = suffixArray text ∧
          ∃ steps final, DC3.RunsWith program w S input.ret steps final result.2 ∧
            DC3.Stores final 0 result.1 ∧
            input.time + steps ≤ sorted.time + C * (text.length + 1)

end Cslib.Algorithms.Lean.SuffixArray
