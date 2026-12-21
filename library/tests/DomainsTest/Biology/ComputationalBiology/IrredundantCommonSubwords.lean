/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Tests for irredundant common subwords and matching statistics

Fixtures over the alphabet `Char`: the strings `ACACGTAC` and `TACGTGTA` of Table 1 of the source,
the strings `xab` and `abzxab` of the page's example, and the short strings `a`, `ab`, `abc` and
`abxbc`. The tests evaluate with `decide` the matching statistics of both Table 1 strings against
each other (the source's two rows), common subwords, covered and uncovered occurrences, left- and
right-maximal occurrences, subwords, the sets of irredundant common subwords, scores of suffixes
and superimposed scores, and check the average common subword scores and instances of
Proposition 1 and of the bound on the number of irredundant common subwords.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.IrredundantCommonSubwords

open Domains.Biology.ComputationalBiology.IrredundantCommonSubwords

/-- The first string of Table 1 of the source, `ACACGTAC`. -/
def tableS₁ : List Char := ['A', 'C', 'A', 'C', 'G', 'T', 'A', 'C']

/-- The second string of Table 1 of the source, `TACGTGTA`. -/
def tableS₂ : List Char := ['T', 'A', 'C', 'G', 'T', 'G', 'T', 'A']

/-- The first string `xab` of the page's example. -/
def pageS₁ : List Char := ['x', 'a', 'b']

/-- The second string `abzxab` of the page's example. -/
def pageS₂ : List Char := ['a', 'b', 'z', 'x', 'a', 'b']

/-! ### Matching statistics -/

/-- The matching statistics of `ACACGTAC` against `TACGTGTA` are `2, 1, 4, 3, 3, 3, 2, 1`
(Table 1, row `l₁`), and they are `0` at the positions `8` and `9` past the end. -/
example : (List.range 10).map (matchingStatistic tableS₁ tableS₂) =
    [2, 1, 4, 3, 3, 3, 2, 1, 0, 0] := by
  decide

/-- The matching statistics of `TACGTGTA` against `ACACGTAC` are `3, 4, 3, 2, 1, 3, 2, 1`
(Table 1, row `l₂`), followed by `0, 0`. -/
example : (List.range 10).map (matchingStatistic tableS₂ tableS₁) =
    [3, 4, 3, 2, 1, 3, 2, 1, 0, 0] := by
  decide

/-- The matching statistics of `xab` against `abzxab` are `3, 2, 1`, followed by `0`. -/
example : (List.range 4).map (matchingStatistic pageS₁ pageS₂) = [3, 2, 1, 0] := by
  decide

/-! ### Common subwords and covered occurrences -/

/-- The empty word is not a common subword. -/
example : ¬IsCommonSubword tableS₁ tableS₂ [] := by
  decide

/-- The occurrence of `a` at position `0` of `ab` is covered by `ab` at the same position. -/
example : IsCovered ['a', 'b'] ['a', 'b'] ['a', 'b'] ['a'] 0 := by
  decide

/-- `IsCovered` does not ask `w` to occur at position `k`: the other common subword `a` of `a` and
`a`, as long as `b`, occurs at position `0` of `a`, so `b` at position `0` counts as covered. -/
example : IsCovered ['a'] ['a'] ['a'] ['b'] 0 := by
  decide

/-- The occurrence of `b` at position `1` of `ab` is covered by `ab` at position `0`. -/
example : IsCovered ['a', 'b'] ['a', 'b'] ['a', 'b'] ['b'] 1 := by
  decide

/-- The occurrence of `ab` at position `0` of `ab` is not covered when both strings are `ab`. -/
example : ¬IsCovered ['a', 'b'] ['a', 'b'] ['a', 'b'] ['a', 'b'] 0 := by
  decide

/-- The occurrence of `bc` at position `1` of `abc` is not covered with respect to `abc` and
`abxbc`: the common subword `ab` at position `0` overlaps it but does not contain it. -/
example : ¬IsCovered ['a', 'b', 'c'] ['a', 'b', 'x', 'b', 'c'] ['a', 'b', 'c'] ['b', 'c'] 1 := by
  decide

/-- The occurrence of `ab` at position `0` of `abc` is not covered with respect to `abc` and
`ab`: `abc` contains it but is not a common subword. -/
example : ¬IsCovered ['a', 'b', 'c'] ['a', 'b'] ['a', 'b', 'c'] ['a', 'b'] 0 := by
  decide

/-! ### Maximal occurrences -/

/-- `ab` at position `0` of `abzxab` and `ACGT` at position `2` of `ACACGTAC` are left-maximal. -/
example : IsLeftMaximal pageS₁ pageS₂ pageS₂ ['a', 'b'] 0 ∧
    IsLeftMaximal tableS₁ tableS₂ tableS₁ ['A', 'C', 'G', 'T'] 2 := by
  decide

/-- `ab` at position `1` of `xab` and `GT` at position `4` of `ACACGTAC` are not left-maximal. -/
example : ¬IsLeftMaximal pageS₁ pageS₂ pageS₁ ['a', 'b'] 1 ∧
    ¬IsLeftMaximal tableS₁ tableS₂ tableS₁ ['G', 'T'] 4 := by
  decide

/-- `xab` at position `0` of `xab` and `ab` at position `0` of `abzxab` are right-maximal, and `a`
at position `0` of `abzxab` is not. -/
example : IsRightMaximal pageS₁ pageS₂ pageS₁ ['x', 'a', 'b'] 0 ∧
    IsRightMaximal pageS₁ pageS₂ pageS₂ ['a', 'b'] 0 ∧
    ¬IsRightMaximal pageS₁ pageS₂ pageS₂ ['a'] 0 := by
  decide

/-! ### Irredundant common subwords -/

/-- The subwords of `abc`: the empty word, the letters, `ab`, `bc` and `abc`. -/
example : subwordFinset ['a', 'b', 'c'] =
    {[], ['a'], ['b'], ['c'], ['a', 'b'], ['b', 'c'], ['a', 'b', 'c']} := by
  decide

/-- The irredundant common subwords of `ACACGTAC` and `TACGTGTA` are `AC`, `ACGT`, `GTA` and
`TAC`. -/
example : irredundantSubwords tableS₁ tableS₂ =
    {['A', 'C'], ['A', 'C', 'G', 'T'], ['G', 'T', 'A'], ['T', 'A', 'C']} := by
  decide

/-- The irredundant common subwords of `xab` and `abzxab` are `xab` and `ab`. -/
example : irredundantSubwords pageS₁ pageS₂ = {['x', 'a', 'b'], ['a', 'b']} := by
  decide

/-- The irredundant common subwords of `abzxab` and `xab` are `xab` and `ab`. -/
example : irredundantSubwords pageS₂ pageS₁ = {['x', 'a', 'b'], ['a', 'b']} := by
  decide

/-! ### Scores -/

/-- The scores of `abcab` laid on an occurrence at position `3`: `0` at position `2`, `5` at `3`,
`4` at `4`, `1` at `7` and `0` at `8`. -/
example : [2, 3, 4, 7, 8].map (suffixScore ['a', 'b', 'c', 'a', 'b'] 3) = [0, 5, 4, 1, 0] := by
  decide

/-- Superimposing the irredundant common subwords of `ACACGTAC` and `TACGTGTA` on `ACACGTAC`
gives its matching statistics. -/
example : (List.range 10).map (superimposedScore tableS₁
    {['A', 'C'], ['A', 'C', 'G', 'T'], ['G', 'T', 'A'], ['T', 'A', 'C']}) =
    [2, 1, 4, 3, 3, 3, 2, 1, 0, 0] := by
  decide

/-- Superimposing `AC` alone on `ACACGTAC` uses its three occurrences, at `0`, `2` and `6`. -/
example : (List.range 9).map (superimposedScore tableS₁ {['A', 'C']}) =
    [2, 1, 2, 1, 0, 0, 2, 1, 0] := by
  decide

/-- Superimposing `xab` alone on `xab` gives the matching statistics `3, 2, 1`: the irredundant
common subword `ab` may be omitted. -/
example : (List.range 4).map (superimposedScore pageS₁ {['x', 'a', 'b']}) = [3, 2, 1, 0] := by
  decide

/-- Superimposing `ab` alone on `xab` gives `0, 2, 1`. -/
example : (List.range 4).map (superimposedScore pageS₁ {['a', 'b']}) = [0, 2, 1, 0] := by
  decide

/-! ### Average common subword scores -/

/-- The average common subword score of `ACACGTAC` against `TACGTGTA` is `19 / 8`. -/
example : averageCommonSubword tableS₁ tableS₂ = 19 / 8 := by
  have h : ∑ i ∈ Finset.range 8, matchingStatistic tableS₁ tableS₂ i = 19 := by
    decide
  rw [averageCommonSubword, ← Nat.cast_sum, show tableS₁.length = 8 from rfl, h]
  norm_num

/-- The average common subword score of `xab` against `abzxab` is `(3 + 2 + 1) / 3 = 2`. -/
example : averageCommonSubword pageS₁ pageS₂ = 2 := by
  have h : ∑ i ∈ Finset.range 3, matchingStatistic pageS₁ pageS₂ i = 6 := by
    decide
  rw [averageCommonSubword, ← Nat.cast_sum, show pageS₁.length = 3 from rfl, h]
  norm_num

/-- The average common subword score of `abzxab` against `xab` is
`(2 + 1 + 0 + 3 + 2 + 1) / 6 = 3 / 2`. -/
example : averageCommonSubword pageS₂ pageS₁ = 3 / 2 := by
  have h : ∑ i ∈ Finset.range 6, matchingStatistic pageS₂ pageS₁ i = 9 := by
    decide
  rw [averageCommonSubword, ← Nat.cast_sum, show pageS₂.length = 6 from rfl, h]
  norm_num

/-! ### Instances of the theorems -/

/-- On `ACACGTAC` against `TACGTGTA`, the positions `k < 8` with `0 < l(k)` and either `k = 0` or
`l(k - 1) ≤ l(k)` are `0`, `2`, `4` and `5`; by `exists_not_isCovered_iff`, these are the positions
of `ACACGTAC` that hold an uncovered occurrence of a common subword. -/
example : (List.range 8).filter (fun k => 0 < matchingStatistic tableS₁ tableS₂ k ∧
    (k = 0 ∨ matchingStatistic tableS₁ tableS₂ (k - 1) ≤ matchingStatistic tableS₁ tableS₂ k)) =
    [0, 2, 4, 5] := by
  decide

/-- Proposition 1 at position `2` of `ACACGTAC`: the superimposed irredundant common subwords give
`l(2) = 4`. -/
example : superimposedScore tableS₁ (irredundantSubwords tableS₁ tableS₂) 2 = 4 := by
  rw [← matchingStatistic_eq_superimposedScore]
  decide

/-- The irredundant common subwords of `ACACGTAC` and `TACGTGTA` number at most `8 + 8`. -/
example : (irredundantSubwords tableS₁ tableS₂).card ≤ 16 :=
  card_irredundantSubwords_le tableS₁ tableS₂

/-- `AC` occurs at position `0` of `ACACGTAC` without being covered, so the other irredundant common
subwords score less than `l(0) = 2` at position `0`. -/
example : superimposedScore tableS₁ ((irredundantSubwords tableS₁ tableS₂).erase ['A', 'C']) 0 <
    matchingStatistic tableS₁ tableS₂ 0 :=
  (superimposedScore_erase_lt_matchingStatistic (k := 0) (by decide) (by decide) (by decide)).2

end DomainsTest.Biology.ComputationalBiology.IrredundantCommonSubwords
