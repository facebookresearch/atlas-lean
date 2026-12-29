/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.FrameshiftScore
public meta import CSLibExt.Bioinformatics.Alignment.FrameshiftScore
public import Mathlib.Algebra.Field.Rat

/-!
# Frameshift-aware score of a coding sequence alignment: tests

Executed fixtures, all with rational scores:

* an alignment of two CDS of $15$ nucleotides in which every class (IM, FSext, InDel, FSinit, MFS)
  is nonempty in both directions: the codon ends of both rows, the grouped codons of the second
  row, the classes in both directions and the score;
* the symmetry of IM, and of the score for a symmetric amino-acid score, on that alignment;
* one-codon alignments: synonymous codons score as identity, two codons with different
  translations do not, and a codon facing three gaps scores the gap cost;
* words and rows that are not CDS: `IsCDS` rejects the four-letter word `ACGT`, written out and
  as the letters of a gapped row, and letters after the last complete codon belong to no codon;
* boundary cases: the empty alignment scores $0$, the empty row has no codon, the entries of a
  shorter row past its end read as gaps, and `alignmentOf` cuts the longer row.
-/

namespace Cslib.Bioinformatics.Alignment.FrameshiftScore.Test

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Alignment.FrameshiftScore

/-- The gapped row spelled by `s`, with `-` for a gap. -/
private def gapped (s : String) : List (Option Char) :=
  s.toList.map fun c => if c = '-' then none else some c

/-- The alignment that pairs, column by column, the gapped rows spelled by `a` and `b`. Its rows
are those two rows when `a` and `b` have the same length; otherwise both are cut to the length of
the shorter one. -/
private def alignmentOf (a b : String) : Alignment Char := (gapped a).zip (gapped b)

/-- A translation of triples of characters: `M` for `ATG`; `K` for `AAA` and `AAG`; `N` for `AAC`
and `AAT`; `F` for `TTT` and `TTC`; `H` for `CAT` and `CAC`; `P`, `G` and `A` for `CC`, `GG` and
`GC` followed by any character; `X` for every other triple. On the codons it names, these are
the amino acids of the standard genetic code. -/
private def toyCode : Char × Char × Char → Char
  | ('A', 'T', 'G') => 'M'
  | ('A', 'A', 'A') => 'K'
  | ('A', 'A', 'G') => 'K'
  | ('A', 'A', 'C') => 'N'
  | ('A', 'A', 'T') => 'N'
  | ('T', 'T', 'T') => 'F'
  | ('T', 'T', 'C') => 'F'
  | ('C', 'A', 'T') => 'H'
  | ('C', 'A', 'C') => 'H'
  | ('C', 'C', _) => 'P'
  | ('G', 'G', _) => 'G'
  | ('G', 'C', _) => 'A'
  | _ => 'X'

/-- Amino-acid score: `4` for identity, `-1` otherwise. -/
private def toyAA (x y : Char) : ℚ := if x = y then 4 else -1

/-- Nucleotide score: `2` for identity, `-1` otherwise. -/
private def toyNuc (a b : Char) : ℚ := if a = b then 2 else -1

/-- The frameshift-aware score with the translation `toyCode`, the scores `toyAA` and `toyNuc`,
`gap = -3`, `fs_open = -5` and `fs_extend = -1`. -/
private def toyScore (aln : Alignment Char) : ℚ :=
  frameshiftScore toyCode toyAA toyNuc (-3) (-5) (-1) aln

/-! ### A fixture with every class

`A = ATG AAA CCC GGG TTT` and `B = ATG AAC CCG GGT CAT`, aligned with a gap of `B` in column `5`
and a gap of `A` in column `12`; `TTT` and `CAT` each face three gaps. -/

private def rowA : List (Option Char) := gapped "ATGAAACCCGGG-TTT---"
private def rowB : List (Option Char) := gapped "ATGAA-CCCGGGT---CAT"
private def fixture : Alignment Char := alignmentOf "ATGAAACCCGGG-TTT---" "ATGAA-CCCGGGT---CAT"

#guard fixture.map Prod.fst = rowA
#guard fixture.map Prod.snd = rowB
#guard IsCDS rowA.reduceOption ∧ IsCDS rowB.reduceOption
-- Each row has `15 / 3 = 5` codons, identified by the columns of their last letters.
#guard codonEnds rowA = {2, 5, 8, 11, 15}
#guard codonEnds rowB = {2, 6, 9, 12, 18}
-- Grouped codons: the codon `AAC` of `B` is split by the gap in column `5`.
#guard (List.range 19).filter (fun k => decide (IsGroupedCodonEnd rowB k)) = [2, 9, 12, 18]
-- From `A` to `B`.
#guard imColumns rowA rowB = {2}
#guard fsExtColumns rowA rowB = {8, 11}
#guard inDelColumns rowA rowB = {15}
#guard fsInitColumns rowA rowB = {5}
#guard mfsColumns rowA rowB = {3, 4}
-- From `B` to `A`.
#guard imColumns rowB rowA = {2}
#guard fsExtColumns rowB rowA = {9}
#guard inDelColumns rowB rowA = {18}
#guard fsInitColumns rowB rowA = {6, 12}
#guard mfsColumns rowB rowA = {3, 4, 6, 10, 11}

/- The score by hand. IM: `s_aa(M, M) = 4`. From `A` to `B`: two FSext codons (`P` against
`CCC`, `G` against `GGG`), `2 · (4/2 - 1) = 2`; one InDel codon, `-3`; one FSinit codon,
`(5 - 1 - 2 - 1) · (-5) = -5`; MFS columns `3` and `4`, `2 · 2/2 = 2`; in all `-4`. From `B` to
`A`: one FSext codon (`P` against `CCG`), `4/2 - 1 = 1`; one InDel codon, `-3`; two FSinit
codons, `(5 - 1 - 1 - 1) · (-5) = -10`; five MFS columns with equal letters, `5`; in all `-7`.
The score is `4 - 4 - 7 = -7`. -/
#guard toyScore fixture = -7
-- Swapping the rows does not change the score, since `toyAA` is symmetric.
#guard toyScore (fixture.map Prod.swap) = -7

example : imColumns rowA rowB = imColumns rowB rowA := imColumns_comm rowA rowB

example : toyScore (fixture.map Prod.swap) = toyScore fixture :=
  frameshiftScore_swap toyCode toyAA toyNuc (-3) (-5) (-1)
    (fun a b => by simp only [toyAA, eq_comm]) fixture

/-! ### One-codon alignments -/

-- `GGA` and `GGC` both code for `G`: the score of identity.
#guard toyScore (alignmentOf "GGA" "GGC") = 4
#guard toyScore (alignmentOf "GGA" "GGA") = 4
-- `GGA` codes for `G` and `GCA` for `A`.
#guard toyScore (alignmentOf "GGA" "GCA") = -1
-- A codon against three gaps: one InDel codon (`-3`) on one side, nothing on the other.
#guard toyScore (alignmentOf "GGA" "---") = -3

/-! ### Rows that are not CDS -/

-- `IsCDS` rejects the four-letter word `ACGT`, written out and as the letters of the gapped row
-- `A-C-GT` (4 is not a multiple of 3).
#guard ¬IsCDS "ACGT".toList
#guard ¬IsCDS (gapped "A-C-GT").reduceOption
-- Four letters make one codon; the fourth letter belongs to no codon.
#guard codonEnds (gapped "ACGT") = {2}
#guard codonEnds (gapped "A-C-GT") = {4}
#guard (codonEnds (gapped "ACGTACGT")).card = 8 / 3
-- The codon `ACG` of the first row, in the columns `0`, `1` and `3`, is not grouped; its letters
-- that face a letter are in the columns `0` and `3`. The letter `T` in column `4` comes after the
-- last codon and is in no class, although it faces a letter.
#guard fsInitColumns (gapped "AC-GT") (gapped "A-CGT") = {3}
#guard mfsColumns (gapped "AC-GT") (gapped "A-CGT") = {0, 3}

/-! ### Boundary cases -/

#guard toyScore [] = 0
-- `alignmentOf` cuts the longer row.
#guard (alignmentOf "AC" "A").map Prod.fst = gapped "A"
-- Rows of different lengths: the entries of the second row past its end read as gaps.
#guard inDelColumns (gapped "ATG") [] = {2}
#guard codonEnds ([] : List (Option Char)) = ∅
#guard imColumns (gapped "ATG") (gapped "AT") = ∅

end Cslib.Bioinformatics.Alignment.FrameshiftScore.Test
