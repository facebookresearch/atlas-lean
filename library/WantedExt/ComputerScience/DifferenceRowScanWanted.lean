/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.DifferentialTransition

/-!
# Counting one difference row by a table scan

For a complete lookup table `s` from `n`-bit to `m`-bit words and an input difference `a`, the scan
visits every first input `i = 0, …, 2 ^ n - 1` in order and increments the bin
`s[i] ⊕ s[i ⊕ a]` of a natural-number histogram over the output differences. It returns the
counts, without dividing by `2 ^ n`.

* `differenceRowScan` is the scan.
* `differenceRowScan_eq` states its contract: the histogram is the full difference row of `s`,
  that is, `2 ^ n` times the row `a` of the normalized difference distribution table
  `differentialTransitionProb`.

Sources: H. M. Heys, "A Tutorial on Linear and Differential Cryptanalysis", Cryptologia 26(3)
(2002), 189–221, §4.2 and Tables 6–7; C. Carlet, *Boolean Functions for Cryptography and Coding
Theory*, Cambridge University Press (2021), §3.4.1.
-/

@[expose] public section

namespace Cslib.Crypto.SymmetricKey

variable {n m : ℕ}

/-- One increment of a natural-number histogram over `m`-bit words: add one to bin `b`. -/
def histogramIncrement (H : BitVec m → ℕ) (b : BitVec m) : BitVec m → ℕ :=
  Function.update H b (H b + 1)

/-- **Counting one difference row by a table scan.** For a complete lookup table `s` from `n`-bit
to `m`-bit words and any input difference `a`, including zero, start from the zero histogram over
the `m`-bit output differences and, for each first input `i = 0, …, 2 ^ n - 1` in increasing order,
increment the bin `s[i] ⊕ s[i ⊕ a]`. The second member `i ⊕ a` of a pair is visited again as a
first input in its own turn. The result is a histogram of counts, not divided by `2 ^ n`.

A `j`-bit word is a `BitVec j`, whose value `toNat` is its integer index, with bit `k` of
weight `2 ^ k`; the table `s[0], …, s[2 ^ n - 1]` is the function `s` on `n`-bit words, and `⊕` is
`^^^` at the indicated width.

Sources: H. M. Heys, Cryptologia 26(3) (2002), §4.2, Tables 6–7 (enumeration over every first
input and tabulation by output difference); C. Carlet, *Boolean Functions for Cryptography and
Coding Theory*, §3.4.1 (differential-table entries for maps from `n` bits to `m` bits). -/
def differenceRowScan (s : BitVec n → BitVec m) (a : BitVec n) : BitVec m → ℕ :=
  (List.finRange (2 ^ n)).foldl
    (fun H i => histogramIncrement H (s (BitVec.ofFin i) ^^^ s (BitVec.ofFin i ^^^ a)))
    (fun _ => 0)

/-- **The contract of the difference-row scan.** For every lookup table `s`, every input
difference `a` (zero included) and every output difference `b`, the scan's bin `b` is the number
of first inputs `i` with `s[i] ⊕ s[i ⊕ a] = b`; equivalently, it is `2 ^ n` times the entry
`(a, b)` of the normalized difference distribution table `differentialTransitionProb`.

The source page assumes `n, m ≥ 1`; the statement holds for all widths.

Sources: H. M. Heys, Cryptologia 26(3) (2002), §4.2, Tables 6–7; C. Carlet, *Boolean Functions
for Cryptography and Coding Theory*, §3.4.1. -/
theorem_wanted differenceRowScan_eq (s : BitVec n → BitVec m) (a : BitVec n) (b : BitVec m) :
    differenceRowScan s a b = (Finset.univ.filter fun x => s x ^^^ s (x ^^^ a) = b).card ∧
      (differenceRowScan s a b : ℚ) = differentialTransitionProb s a b * 2 ^ n

end Cslib.Crypto.SymmetricKey
