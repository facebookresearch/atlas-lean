/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.StringMatching.Manacher
public import CSLibExt.Algorithms.Lean.StringMatching.MaximalPalindromicRadii

/-! # Correctness and instruction bound for Manacher's scan -/

namespace Cslib.Algorithms.Lean.StringMatching

open Cslib.Computability.Machines.WordRAM

/-- **Manacher's algorithm computes all palindromic radii in linear time.** There is a constant
$K$ uniform in the alphabet, the word $s$ of length $n$, the bit width $b$ and the letter coding.
Use any $b$ with $3n+2 \le 2^b$ and any one-word code injective on the letters occurring in $s$.
Starting with $n$ followed by the codes and zeros elsewhere, the mirror-and-extend program halts
within $K(n+1)$ word-RAM instructions. For each center $0 \le c \le 2n$, cell $n+1+c$ holds the
largest integer $k \ge 0$ for which $s[\lfloor c/2\rfloor-k,\lceil c/2\rceil+k)$ is in bounds and
palindromic. Registers 11 and 12 give the zero-based start and length of an in-bounds palindrome
at least as long as every palindromic factor of $s$. This includes the empty word.

Source: ATLAS, *Manacher's algorithm computes all palindromic radii in linear time*, main
statement. Its references are G. Manacher, *A New Linear-Time On-Line Algorithm for Finding the
Smallest Initial Palindrome of a String*, Journal of the ACM 22(3), 1975 (not read; unverified),
and A. Apostolico, D. Breslauer and Z. Galil, *Parallel Detection of All Palindromes in a String*,
Theoretical Computer Science 141(1–2), 1995 (not read; unverified). -/
public theorem_wanted manacher_correct_linear_time :
    ∃ K : Nat, ∀ (α : Type*) (s : List α) (b : Nat) (code : α → BitVec b),
      3 * s.length + 2 ≤ 2 ^ b → Set.InjOn code {a | a ∈ s} →
      ∃ (t : Nat) (out : State b (3 * s.length + 2)),
        t ≤ K * (s.length + 1) ∧ runExact manacherProgram t (manacherInput s code) = some out ∧
        (∀ c : Fin (2 * s.length + 1),
          (out.mem ⟨s.length + 1 + c.val, by omega⟩).toNat = maximalPalindromicRadius s c) ∧
        let i := (out.reg 11).toNat
        let len := (out.reg 12).toNat
        i + len ≤ s.length ∧ ((s.drop i).take len).Palindrome ∧
          ∀ u : List α, u.IsInfix s → u.Palindrome → u.length ≤ len

end Cslib.Algorithms.Lean.StringMatching
