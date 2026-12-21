/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.SuperstringRepeats

/-!
# Tests for shortest common superstrings and long repeats

* The common superstrings `ACGT`, `ACGCGT` and `ACGTTTTTCGT` of the source's example
  `{ACG, CGT}` (Section 4).
* Shortest common superstrings computed by brute force over the binary alphabet: `binaryStrings n`
  lists every binary string of length `n`, so a common superstring `g` is shortest when no string
  in these lists for `n < |g|` is a common superstring.
* An overlapping repeat (`0` for `false`, `1` for `true`): the reads `101` and `010` of length `3`
  of the genome `1010101`, in which `10101`, of length `5 > 2 * 3 - 2`, occurs at the overlapping
  locations `0` and `2`. A shortest common superstring of them, `1010`, is strictly shorter than
  the genome, as the theorem says. Deleting the `y` of the occurrence at `2` (`r = x y z` with
  `x = 10`, `y = 1`, `z = 01`) breaks the occurrence at `0`, and still leaves a common superstring.
* The source's example (Section 7): the reads of length `3` of `AATTCCAGCTGATTCCAGT`, in which
  `TTCCAG` occurs at locations `2` and `12`. A shortest common superstring of them exists, and each
  is strictly shorter than the genome; `AATTCCAGCTGATAGT` is a common superstring of length `16`.
* Reads of length `ℓ = 0`: the empty string is the shortest common superstring of `{[]}`, and no
  string, not even the empty one, occurs in it at two different locations.
-/

namespace Cslib.Bioinformatics.Assembly.SuperstringRepeats

open Cslib.Algorithms.Lean.StringMatching (MatchAt)

/-! ## Common superstrings of the source's example `{ACG, CGT}` -/

/-- `ACGT`, `ACGCGT` and `ACGTTTTTCGT` are common superstrings of `{ACG, CGT}`. -/
theorem test_isCommonSuperstring_source :
    let S : Finset (List Char) := {['A', 'C', 'G'], ['C', 'G', 'T']}
    IsCommonSuperstring S ['A', 'C', 'G', 'T'] ∧
      IsCommonSuperstring S ['A', 'C', 'G', 'C', 'G', 'T'] ∧
      IsCommonSuperstring S ['A', 'C', 'G', 'T', 'T', 'T', 'T', 'T', 'C', 'G', 'T'] := by
  decide

/-- `ACG` alone is no common superstring of `{ACG, CGT}`. -/
theorem test_not_isCommonSuperstring_source :
    ¬IsCommonSuperstring ({['A', 'C', 'G'], ['C', 'G', 'T']} : Finset (List Char))
      ['A', 'C', 'G'] := by
  decide

/-! ## Brute force over the binary alphabet -/

/-- Every binary string of length `n`. -/
def binaryStrings : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (binaryStrings n).flatMap fun l => [false :: l, true :: l]

/-- `binaryStrings` lists every binary string. -/
theorem mem_binaryStrings (l : List Bool) : l ∈ binaryStrings l.length := by
  induction l with
  | nil => simp [binaryStrings]
  | cons b l ih =>
    simp only [List.length_cons, binaryStrings, List.mem_flatMap]
    exact ⟨l, ih, by cases b <;> simp⟩

/-- A common superstring `g` of binary reads is shortest when no binary string shorter than `g`
is a common superstring. -/
theorem isShortestCommonSuperstring_of_binaryStrings {S : Finset (List Bool)} {g : List Bool}
    (hg : IsCommonSuperstring S g)
    (h : ∀ n < g.length, ∀ l ∈ binaryStrings n, ¬IsCommonSuperstring S l) :
    IsShortestCommonSuperstring S g :=
  ⟨hg, fun g' hg' => Nat.le_of_not_lt fun hlt => h _ hlt g' (mem_binaryStrings g') hg'⟩

/-- `101` is a shortest common superstring of `{10, 01}`. -/
theorem test_scs_two_reads :
    IsShortestCommonSuperstring ({[true, false], [false, true]} : Finset (List Bool))
      [true, false, true] :=
  isShortestCommonSuperstring_of_binaryStrings (by decide) (by decide)

/-- `1001` is a common superstring of `{10, 01}`, but no shortest one. -/
theorem test_not_scs_two_reads :
    IsCommonSuperstring ({[true, false], [false, true]} : Finset (List Bool))
        [true, false, false, true] ∧
      ¬IsShortestCommonSuperstring ({[true, false], [false, true]} : Finset (List Bool))
        [true, false, false, true] :=
  ⟨by decide, fun h => absurd (h.2 _ test_scs_two_reads.1) (by decide)⟩

/-! ## An overlapping repeat -/

/-- The reads `101` and `010` of length `3` of the genome `1010101`. -/
def overlapReads : Finset (List Bool) := {[true, false, true], [false, true, false]}

/-- The genome `1010101`. -/
def overlapGenome : List Bool := [true, false, true, false, true, false, true]

/-- The reads are the substrings of length `3` of the genome. -/
theorem test_overlapReads_eq :
    overlapReads = ((List.range 5).map fun k => (overlapGenome.drop k).take 3).toFinset := by
  decide

/-- `10101`, of length `5 > 2 * 3 - 2`, occurs in the genome at the overlapping locations `0` and
`2`. -/
theorem test_overlapGenome_repeat :
    MatchAt [true, false, true, false, true] overlapGenome 0 ∧
      MatchAt [true, false, true, false, true] overlapGenome 2 := by
  decide

/-- Every shortest common superstring of the reads is strictly shorter than the genome. -/
theorem test_overlap_scs_shorter (g : List Bool)
    (hg : IsShortestCommonSuperstring overlapReads g) : g.length < overlapGenome.length :=
  (isShortestCommonSuperstring_collapses_long_repeats (ℓ := 3) (by decide)).2 overlapGenome
    [true, false, true, false, true] (by decide) (by decide)
    ⟨0, 2, by decide, test_overlapGenome_repeat⟩ g hg

/-- `1010` is a shortest common superstring of the reads. -/
theorem test_overlap_scs : IsShortestCommonSuperstring overlapReads [true, false, true, false] :=
  isShortestCommonSuperstring_of_binaryStrings (by decide) (by decide)

/-- Deleting the `y = 1` of the occurrence of `10101` at `2` (positions `4` to `4`) breaks its
occurrence at `0`, and still leaves a common superstring of the reads. -/
theorem test_overlap_deletion :
    overlapGenome.take 4 ++ overlapGenome.drop 5 = [true, false, true, false, false, true] ∧
      ¬[true, false, true, false, true] <:+: [true, false, true, false, false, true] ∧
      IsCommonSuperstring overlapReads [true, false, true, false, false, true] := by
  decide

/-! ## The source's example (Section 7) -/

/-- The genome `AATTCCAGCTGATTCCAGT` of the source's example. -/
def sourceGenome : List Char :=
  ['A', 'A', 'T', 'T', 'C', 'C', 'A', 'G', 'C', 'T', 'G', 'A', 'T', 'T', 'C', 'C', 'A', 'G', 'T']

/-- Its reads: its substrings of length `3`. -/
def sourceReads : Finset (List Char) :=
  ((List.range 17).map fun k => (sourceGenome.drop k).take 3).toFinset

/-- The reads have length `3`. -/
theorem test_sourceReads_length : ∀ s ∈ sourceReads, s.length = 3 := by decide

/-- The genome is a common superstring of its reads. -/
theorem test_sourceGenome_isCommonSuperstring : IsCommonSuperstring sourceReads sourceGenome := by
  decide

/-- `TTCCAG`, of length `6 > 2 * 3 - 2`, occurs in the genome at locations `2` and `12`. -/
theorem test_sourceGenome_repeat :
    MatchAt ['T', 'T', 'C', 'C', 'A', 'G'] sourceGenome 2 ∧
      MatchAt ['T', 'T', 'C', 'C', 'A', 'G'] sourceGenome 12 := by
  decide

/-- The reads have a shortest common superstring, and every one is strictly shorter than the
genome. -/
theorem test_source_scs_shorter :
    (∃ g, IsShortestCommonSuperstring sourceReads g) ∧
      ∀ g, IsShortestCommonSuperstring sourceReads g → g.length < sourceGenome.length :=
  ⟨exists_isShortestCommonSuperstring sourceReads,
    (isShortestCommonSuperstring_collapses_long_repeats test_sourceReads_length).2 sourceGenome
      ['T', 'T', 'C', 'C', 'A', 'G'] test_sourceGenome_isCommonSuperstring (by decide)
      ⟨2, 12, by decide, test_sourceGenome_repeat⟩⟩

/-- The source's solution `AATTCCAGCTGATAGT` is a common superstring of the reads, of length `16`.
-/
theorem test_source_solution :
    IsCommonSuperstring sourceReads
        ['A', 'A', 'T', 'T', 'C', 'C', 'A', 'G', 'C', 'T', 'G', 'A', 'T', 'A', 'G', 'T'] ∧
      ['A', 'A', 'T', 'T', 'C', 'C', 'A', 'G', 'C', 'T', 'G', 'A', 'T', 'A', 'G', 'T'].length =
        16 := by
  decide

/-! ## Reads of length `0` -/

/-- The empty string is a shortest common superstring of `{[]}`. -/
theorem test_scs_empty : IsShortestCommonSuperstring ({[]} : Finset (List ℕ)) [] :=
  ⟨by decide, fun _ _ => Nat.zero_le _⟩

/-- For `ℓ = 0` the first clause covers the empty string `r`, of length `0 > 2 * 0 - 2`: it occurs
in the shortest common superstring `[]` of `{[]}` at one location only. -/
theorem test_scs_empty_no_repeat :
    ¬∃ i j, i ≠ j ∧ MatchAt ([] : List ℕ) [] i ∧ MatchAt ([] : List ℕ) [] j :=
  (isShortestCommonSuperstring_collapses_long_repeats (ℓ := 0) (by decide)).1 [] test_scs_empty []
    (by decide)

/-- In `[0]` the empty string occurs at the two locations `0` and `1`, so `[0]` is no shortest
common superstring of `{[]}`. -/
theorem test_not_scs_empty :
    ¬IsShortestCommonSuperstring ({[]} : Finset (List ℕ)) [0] := fun h =>
  (isShortestCommonSuperstring_collapses_long_repeats (ℓ := 0) (by decide)).1 [0] h []
    (by decide) ⟨0, 1, by decide, by decide, by decide⟩

#print axioms isShortestCommonSuperstring_collapses_long_repeats
#print axioms exists_isShortestCommonSuperstring
#print axioms test_overlap_scs_shorter
#print axioms test_overlap_scs
#print axioms test_overlap_deletion
#print axioms test_source_scs_shorter
#print axioms test_source_solution
#print axioms test_scs_two_reads
#print axioms test_not_scs_empty

end Cslib.Bioinformatics.Assembly.SuperstringRepeats
