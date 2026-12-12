/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnIndex
public meta import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnIndex
public import Mathlib.Data.Char
public meta import Mathlib.Data.Char

/-!
# Tests for the implicit compressed de Bruijn graph over a suffix-array index

Executed fixtures, rows counted from `0`:

* the string `ACTACGTACGTACG$` of Table 1 and Figs. 1–3 of Beller and Ohlebusch (2016), written as
  `t$` with the sentinel `⊥`, for `k = 3`: its suffix array, the only right-maximal `3`-mer `ACG`
  and the only left-maximal one `TAC`, the records `(len, lb, size, suffix_lb)` of the four nodes
  `ACTA`, `TACG`, `CGTA` and `CG$` (those of Fig. 3, except the `suffix_lb` of the stop node `CG$`)
  with the occurrence list of `TACG`, the bit vector `B_r` with its ranks, and the rows of backward
  search on the Burrows–Wheeler transform;
* the string `ABABBBAC$` for `k = 2`, with three right-maximal `2`-mers `AB`, `BA`, `BB` and ranks
  up to `6`: the rank test on words whose first row is the first row of a right-maximal interval,
  its last row, or a row outside every such interval;
* the string `ABAB` without a sentinel for `k = 3`, whose short rows `AB` and `B` are right-maximal
  repeats (the virtual end character counts) but carry no bit, and the string `CACA`, in which the
  virtual start character makes `CA` left-maximal.

Closed checks instantiate the record theorems and the rank test. Each run throws on a
disagreement.
-/

set_option linter.hashCommand false
set_option linter.privateModule false

namespace Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex

open Cslib.Algorithms.Lean.SuffixArray Cslib.Bioinformatics.Indexing

/-- A word over `WithBot Char`. -/
def w (s : String) : List (WithBot Char) := s.toList.map (↑)

/-- The text `ACTACGTACGTACG` of Table 1 of Beller and Ohlebusch (2016). -/
def t₁ : List Char := "ACTACGTACGTACG".toList

/-- `S₁ = ACTACGTACGTACG$`, with the sentinel `⊥`. -/
def S₁ : List (WithBot Char) := BWT.withSentinel t₁

/-- The `3`-mers of `S₁`, in order of position. -/
def kmers₁ : List (List (WithBot Char)) := (List.range 13).map fun i => (S₁.drop i).take 3

-- Table 1: the suffix array (zero-based positions and rows).
#guard suffixArray S₁ = [14, 11, 7, 3, 0, 12, 8, 4, 1, 13, 9, 5, 10, 6, 2]
#guard rowSuffix S₁ 12 = w "TACG" ++ [⊥] ∧ rowKmer 3 S₁ 12 = w "TAC"
#guard rowSuffix S₁ 0 = [⊥] ∧ rowKmer 3 S₁ 0 = [⊥]

-- `ACG` is the only right-maximal `3`-mer (followed by `T` and `$`), `TAC` the only left-maximal
-- one (preceded by `C` and `G`).
#guard (kmers₁.filter fun u => decide (IsRightMaximal S₁ u)).dedup = [w "ACG"]
#guard (kmers₁.filter fun u => decide (IsLeftMaximal S₁ u)).dedup = [w "TAC"]
#guard ¬IsLeftMaximal S₁ (w "ACT") ∧ ¬IsRightMaximal S₁ (w "TAC") ∧ ¬IsLeftMaximal S₁ (w "ACG")
-- The empty word is followed by `A`, `C`, `G`, `T`, `$` and the virtual end character.
#guard IsRightMaximal S₁ [] ∧ IsLeftMaximal S₁ (w "A")

-- Fig. 3: the records `(len, lb, size, suffix_lb)` of the four nodes, zero-based. For the stop node
-- `CG$`, Fig. 3 lists as `suffix_lb` the row of the suffix `$` (row `0` here); `nodeRecord` gives
-- row `5`, the first row of its length-`3` suffix `CG$`.
#guard nodeRecord 3 S₁ (w "TACG") = ⟨4, 12, 3, 1⟩
#guard nodeRecord 3 S₁ (w "ACTA") = ⟨4, 4, 1, 8⟩
#guard nodeRecord 3 S₁ (w "CGTA") = ⟨4, 6, 2, 10⟩
#guard nodeRecord 3 S₁ (w "CG" ++ [⊥]) = ⟨3, 5, 1, 5⟩
#guard (SuffixArraySearch.saSearch S₁ [⊥]).1 = 0 ∧
  (SuffixArraySearch.saSearch S₁ (w "CG" ++ [⊥])).1 = 5
-- `TACG` occurs at `10`, `6` and `2` (rows `12`, `13`, `14`); `CGTA` at `8` and `4`.
#guard positions S₁ (nodeRecord 3 S₁ (w "TACG")) = [10, 6, 2]
#guard positions S₁ (nodeRecord 3 S₁ (w "CGTA")) = [8, 4]
#guard positions S₁ (nodeRecord 3 S₁ (w "GTAG")) = []

-- The FM-index: backward search on the Burrows–Wheeler transform finds the same rows.
#guard BWT.backwardSearch (BWT.bwt t₁) "TACG".toList = (12, 15)
#guard BWT.backwardSearch (BWT.bwt t₁) "CGTA".toList = (6, 8)

-- Table 1: `B_r` for `k = 3` marks rows `1` and `3`, the ends of the `ACG`-interval `[1, 4)`.
#guard rightMaxBits 3 S₁ = [false, true, false, true, false, false, false, false, false, false,
  false, false, false, false, false]
#guard (List.range 15).map (rank1 (rightMaxBits 3 S₁)) =
  [0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
-- Algorithm 2 on the `TACG`-interval `[12, 15)`: `rank_1(B_r, 12) = 2` is even and `B_r[12] = 0`;
-- on the `ACG$`-interval `[1, 2)`: `rank_1(B_r, 1) = 1` is odd.
#guard rank1 (rightMaxBits 3 S₁) 12 = 2 ∧ (rightMaxBits 3 S₁).getD 12 false = false
#guard rank1 (rightMaxBits 3 S₁) 1 = 1

/-- `S₂ = ABABBBAC$`, with the sentinel `⊥`. -/
def S₂ : List (WithBot Char) := BWT.withSentinel "ABABBBAC".toList

#guard suffixArray S₂ = [8, 0, 2, 6, 1, 5, 4, 3, 7]
-- Three right-maximal `2`-mers, `AB` (rows `1, 2`), `BA` (rows `4, 5`) and `BB` (rows `6, 7`).
#guard rightMaxBits 2 S₂ = [false, true, true, false, true, true, true, true, false]
#guard (List.range 9).map (rank1 (rightMaxBits 2 S₂)) = [0, 1, 2, 2, 3, 4, 5, 6, 6]
-- The rank test: the interval of `ABA` starts at row `1` (odd rank), that of `ABB` at row `2`,
-- the last row of the `AB`-interval (even rank, bit set), that of `BBB` at row `7`, and that of
-- `AC` at row `3`, outside every right-maximal interval (even rank, no bit).
#guard (SuffixArraySearch.saSearch S₂ (w "ABA")).1 = 1 ∧ rank1 (rightMaxBits 2 S₂) 1 % 2 = 1
#guard (SuffixArraySearch.saSearch S₂ (w "ABB")).1 = 2 ∧ rank1 (rightMaxBits 2 S₂) 2 % 2 = 0 ∧
  (rightMaxBits 2 S₂).getD 2 false = true
#guard (SuffixArraySearch.saSearch S₂ (w "BBB")).1 = 7 ∧ rank1 (rightMaxBits 2 S₂) 7 % 2 = 0 ∧
  (rightMaxBits 2 S₂).getD 7 false = true
#guard (SuffixArraySearch.saSearch S₂ (w "AC")).1 = 3 ∧ rank1 (rightMaxBits 2 S₂) 3 % 2 = 0 ∧
  (rightMaxBits 2 S₂).getD 3 false = false
#guard IsRightMaximal S₂ ((w "ABB").take 2) ∧ ¬IsRightMaximal S₂ ((w "AC").take 2)

/-- `S₃ = ABAB`, without a sentinel. -/
def S₃ : List Char := "ABAB".toList

-- Rows `AB` and `B` are shorter than `k = 3`; their words are right-maximal repeats (each is also
-- followed by the virtual end character), but no bit is set.
#guard suffixArray S₃ = [2, 0, 3, 1]
#guard IsRightMaximal S₃ (rowKmer 3 S₃ 0) ∧ IsRightMaximal S₃ (rowKmer 3 S₃ 2)
#guard rightMaxBits 3 S₃ = [false, false, false, false]
-- For `k = 2` the interval of `AB` is rows `0, 1`.
#guard rightMaxBits 2 S₃ = [true, true, false, false]

-- In `CACA`, the occurrences of `CA` follow the virtual start character and `A`.
#guard IsLeftMaximal "CACA".toList "CA".toList ∧ ¬IsLeftMaximal "CACAC".toList "AC".toList

/-! ### Closed checks -/

example : (nodeRecord 3 S₁ (w "TACG")).lb ≤ 13 ∧
    13 < (nodeRecord 3 S₁ (w "TACG")).lb + (nodeRecord 3 S₁ (w "TACG")).size ↔
      w "TACG" <+: rowSuffix S₁ 13 :=
  lb_le_and_lt_iff (by decide)

example (p : ℕ) : p ∈ positions S₁ (nodeRecord 3 S₁ (w "TACG")) ↔
    Cslib.Algorithms.Lean.StringMatching.MatchAt (w "TACG") S₁ p :=
  mem_positions_nodeRecord_iff (by decide)

example : (¬∃ u, u.length = 2 ∧ IsRightMaximal S₂ u ∧
        ∀ r < S₂.length, w "AC" <+: rowSuffix S₂ r → u <+: rowSuffix S₂ r) ↔
      Even (rank1 (rightMaxBits 2 S₂) (SuffixArraySearch.saSearch S₂ (w "AC")).1) ∧
        (rightMaxBits 2 S₂).getD (SuffixArraySearch.saSearch S₂ (w "AC")).1 false = false :=
  not_exists_subinterval_iff (by decide) (by decide) (by decide)

end Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex
