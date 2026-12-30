/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Parallel.PrefixSum
public import CSLibExt.Complexity.NPComplete.DoubleDigestDefs

/-!
# D-gaps and prefix sums of document identifiers

Both transforms accept arbitrary lists of natural numbers. Positions in the lists
are numbered from zero.
-/

@[expose] public section

namespace Cslib.InformationRetrieval

open Cslib.Algorithms.Lean.Parallel.PrefixSum
open MetaMathlibExt.Complexity.NPComplete.DoubleDigest

/-- **D-gaps.** Keep the first document identifier and subtract each identifier from
the next, truncating at zero. This extends the convention for strictly increasing lists
of positive identifiers to all lists of natural numbers.

Source: [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*
(Article 125)][pibiri2021inverted] (not read; unverified).

Source: [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*
(Section 2.11, p. 12)][pibiri2020invertedv2] (not read; unverified).

Source: [J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*
(Section 8, p. 22)][zobel2006inverted] (not read; unverified).

Source: [C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*
(Section 5.3, Table 5.3, p. 96)][manning2008iir] (not read; unverified). -/
def gaps (l : List ℕ) : List ℕ := l.zipWith (· - ·) (0 :: l)

/-- The empty list has no d-gaps. -/
@[simp] theorem gaps_nil : gaps [] = [] := by simp [gaps]

/-- The d-gap transform preserves length, including for repeated or decreasing inputs. -/
@[simp] theorem length_gaps (l : List ℕ) : (gaps l).length = l.length := by
  simp [gaps]

/-- On a nonempty list the first d-gap is the first identifier, followed by the
consecutive differences `fragments` of the original list. -/
theorem gaps_cons (d : ℕ) (l : List ℕ) : gaps (d :: l) = d :: fragments (d :: l) := by
  simp [gaps, fragments]

/-- Each d-gap after the first is the current identifier minus its immediate predecessor
in the input, truncated at zero. -/
theorem getElem_gaps_succ (l : List ℕ) (i : ℕ) (hi : i + 1 < l.length) :
    (gaps l)[i + 1]'(by simpa using hi) = l[i + 1] - l[i] := by
  simp only [gaps, List.getElem_zipWith, List.getElem_cons_succ]

/-- For a nondecreasing adjacent pair, the corresponding d-gap agrees with integer
subtraction. No order condition is needed on the rest of the list. -/
theorem intCast_getElem_gaps_succ (l : List ℕ) (i : ℕ) (hi : i + 1 < l.length)
    (hle : l[i] ≤ l[i + 1]) :
    ((gaps l)[i + 1]'(by simpa using hi) : ℤ) = (l[i + 1] : ℤ) - l[i] := by
  rw [getElem_gaps_succ l i hi, Int.ofNat_sub hle]

/-- **Prefix sums.** Each position contains the sum of the input through that position.
The empty prefix contributes no entry.

Source: [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*
(Section 2.11, p. 12)][pibiri2020invertedv2] (not read; unverified). -/
def prefixSums (l : List ℕ) : List ℕ := (l.scanl (· + ·) 0).tail

/-- The empty list has no nonempty prefixes. -/
@[simp] theorem prefixSums_nil : prefixSums [] = [] := by simp [prefixSums]

/-- Prefix summation preserves the number of entries. -/
@[simp] theorem length_prefixSums (l : List ℕ) : (prefixSums l).length = l.length := by
  simp [prefixSums]

/-- Adding the empty prefix sum at the front gives the list of cut points. -/
theorem cons_prefixSums_eq_cutPoints (l : List ℕ) : 0 :: prefixSums l = cutPoints l := by
  cases l <;> simp [prefixSums, cutPoints]

/-- Entry `i` of the prefix sums is the sum of the first `i + 1` inputs. -/
theorem getElem_prefixSums (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    (prefixSums l)[i]'(by simpa using hi) = (l.take (i + 1)).sum := by
  simp only [prefixSums, List.getElem_tail, List.getElem_scanl, List.sum_eq_foldl]

/-- At every input position, the prefix sum is the additive form of the inclusive
prefix product on the same entries, with the input extended by zeros. -/
theorem getElem_prefixSums_eq_prefixProd (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    (prefixSums l)[i]'(by simpa using hi) =
      (prefixProd (fun j => Multiplicative.ofAdd (l.getD j 0)) i).toAdd := by
  rw [getElem_prefixSums l i hi, prefixProd, seg, toAdd_list_sum]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [Nat.min_eq_left hi]
  · intro j hj _
    rw [List.length_take] at hj
    have hj' := (lt_min_iff.mp hj).2
    simp [hj']

end Cslib.InformationRetrieval
