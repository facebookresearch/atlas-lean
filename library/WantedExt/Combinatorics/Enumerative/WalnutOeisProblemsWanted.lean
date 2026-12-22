/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.List.Infix
public import MathlibExt.Combinatorics.Enumerative.AntiTribonacci
public import MathlibExt.Combinatorics.Enumerative.TernaryCoefficientShape
public import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumGap
public import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumPalindromeLimit
public import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumPalindrome
public import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumDigitSums
public import MathlibExt.Combinatorics.Enumerative.WalnutOeisProblemsMemGreedySubsumfreeIff
public import MathlibExt.Combinatorics.Enumerative.ZaslavskyAntiFibonacci

/-!
# Problems from the OEIS settled with Walnut

Statements from Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to
Solve Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article
25.3.8 (arXiv:2503.04122): the theorem of Hajdu, Tijdeman, and Varga on
`(x-1)^c (x+1)^d` modulo `3`, Kimberling's conjecture on the anti-Tribonacci
sequence, and the greedy `3`-subsumfree sequences `S_{1,2,3}`, `S_{1,3,4}`,
`S_{1,4,5}`; and the gaps between unsums of upper Wythoff numbers (Section 2, Lemmas 1-9).
Zaslavsky's description of the anti-Fibonacci numbers (Theorem 11) is proved in
`MathlibExt.Combinatorics.Enumerative.ZaslavskyAntiFibonacci`.
The theorem `mem_greedySubsumfree_iff` on the greedy `3`-subsumfree sequences is proved in
`MathlibExt.Combinatorics.Enumerative.WalnutOeisProblemsMemGreedySubsumfreeIff`, and
`greedySubsumfreeBelow` is defined there.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Mex of $\{1, 2, 3, 6\}$.** The least positive integer not in $\{1, 2, 3, 6\}$ is $4$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public theorem antiTribonacciMex_example : antiTribonacciMex {1, 2, 3, 6} = 4 := by
  set_option maxRecDepth 100000 in
  decide

/-- **First members of $S_{1,2,3}$.** The members of the greedy $3$-subsumfree sequence
$S_{1,2,3}$ below $26$ are exactly $1, 2, 3, 4, 5, 13, 14, 15, 25$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 6. -/
public theorem greedySubsumfreeBelow_one_two_three :
    greedySubsumfreeBelow 1 2 3 26 = {1, 2, 3, 4, 5, 13, 14, 15, 25} := by
  set_option maxRecDepth 100000 in
  decide

/-- **A word $3V3$ between markers is followed by a word starting with $3V$.** Let $V$ be a
finite word of natural numbers, and suppose that the $j$-th word between markers of the unsum
gap sequence is $3V3$. Then $3V$ is a prefix of the $(j+1)$-th word between markers, and if the
$(j+1)$-th word has the same digit sum as the $j$-th word, then the two words are equal.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Lemma 6 (`jis-2025-25.3.8-lem-6`). -/
public theorem_wanted upperWythoffUnsumWord_prefix_next {j : ℕ} {V : List ℕ}
    (h : upperWythoffUnsumWord j = 3 :: V ++ [3]) :
    (3 :: V) <+: upperWythoffUnsumWord (j + 1) ∧
      ((upperWythoffUnsumWord (j + 1)).sum = (upperWythoffUnsumWord j).sum →
        upperWythoffUnsumWord (j + 1) = upperWythoffUnsumWord j)

end

end MetaMathlibExt
