/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.FragmentSeedingSensitivity
import Mathlib.Tactic.NormNum

/-!
# Tests for fragment-seeding sensitivity

The query `qNum` has the `11` letters `10, …, 20`, so that every fragment is told apart by its
letters. Fragments have length `3` (`l₀ = 6`), except where a test needs length `1` or `2`. The
windows start inside a fragment (`a = 1`, `a = 2`) and at a fragment boundary (`a = 3`), and
some end exactly at a fragment end, so that strict and non-strict containment differ. The
guaranteed count is checked where natural-number division rounds down (`L = 7`, `L = 10`),
where it is exact (`L = 8`) and for an odd `l₀ = 5`, whose fragments have length `⌊5 / 2⌋ = 2`.
The hit positions `pos₁` repeat a position, meet the gap bound `l₀ = 5` exactly and then
decrease, and the identity estimates `ident₁` differ from fragment to fragment.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.FragmentSeedingSensitivity

open Cslib.Algorithms.Lean (Alignment IsAlignment)
open Domains.Biology.ComputationalBiology.FragmentSeedingSensitivity

/-- A query whose letters `10, …, 20` are all distinct. -/
def qNum : List ℕ := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

/-! ### Fragments -/

example : fragment qNum 3 0 = [10, 11, 12] := by decide

example : fragment qNum 3 2 = [16, 17, 18] := by decide

/-- The last fragment is cut short where the query ends. -/
example : fragment qNum 3 3 = [19, 20] := by decide

example : fragment qNum 3 4 = [] := by decide

example : fragment qNum 2 1 = [12, 13] := by decide

/-! ### Contained fragments -/

/-- The window of the positions `2..11` contains the fragments `1, 2, 3` (positions `3..11`), not
the fragment `0` (positions `0..2`); the fragment `3` ends exactly at the window's end. -/
example : containedFragments 3 2 10 = {1, 2, 3} := by decide

/-- The window of the positions `1..7` contains only the fragment `1` (positions `3..5`); the
fragment `2` (positions `6..8`) sticks out by one position. -/
example : containedFragments 3 1 7 = {1} := by decide

/-- A window that starts at a fragment boundary: the positions `3..8` contain the fragments `1`
and `2`, both touching the window's ends. -/
example : containedFragments 3 3 6 = {1, 2} := by decide

/-- With fragments of length `1`, the window of the positions `3, 4` contains the fragments
`3, 4`. -/
example : containedFragments 1 3 2 = {3, 4} := by decide

/-- A window shorter than a fragment contains no fragment. -/
example : containedFragments 3 4 2 = ∅ := by decide

example : (containedFragments 3 2 10).card = 3 := by decide

/-! ### The guaranteed number of fragments -/

/-- `⌊(10 - 3 + 1) / 3⌋ = 2`. -/
example : minContained 6 10 = 2 := by decide

/-- `⌊(8 - 3 + 1) / 3⌋ = 2`, with exact division. -/
example : minContained 6 8 = 2 := by decide

/-- `⌊(7 - 3 + 1) / 3⌋ = 1`. -/
example : minContained 6 7 = 1 := by decide

/-- `⌊(4 - 2 + 1) / 2⌋ = 1`. -/
example : minContained 4 4 = 1 := by decide

/-- An empty window is guaranteed no fragment of length `1`. -/
example : minContained 2 0 = 0 := by decide

/-- For an odd `l₀ = 5` the fragments have length `⌊5 / 2⌋ = 2`, and `⌊(7 + 1 - 2) / 2⌋ = 3`. -/
example : minContained 5 7 = 3 := by decide

/-- The window of the positions `2..11` contains one fragment more than the guaranteed `2`. -/
example : minContained 6 10 < (containedFragments (6 / 2) 2 10).card := by decide

/-- The window of the positions `1..7` contains exactly the guaranteed `1` fragment. -/
example : (containedFragments (6 / 2) 1 7).card = minContained 6 7 := by decide

example : minContained 6 10 ≤ (containedFragments (6 / 2) 5 10).card :=
  minContained_le_card_containedFragments (by norm_num)

example : 1 ≤ minContained 6 10 := one_le_minContained (by norm_num) (by norm_num)

/-! ### Fragments along an alignment -/

/-- An alignment of the window `qNum[1..4] = [11, 12, 13, 14]` to `[11, 12, 7, 13]` with one
inserted letter `7` and one deleted letter `14`. -/
def align₁ : Alignment ℕ :=
  [(some 11, some 11), (some 12, some 12), (none, some 7), (some 13, some 13), (some 14, none)]

example : IsAlignment align₁ ((qNum.drop 1).take 4) [11, 12, 7, 13] := by
  unfold IsAlignment align₁ qNum
  decide

/-- The window `qNum[1..4]` contains only the fragment `1` of length `2`. -/
example : containedFragments 2 1 4 = {1} := by decide

/-- The block of `align₁` that carries the fragment `1`, `[12, 13]`, aligns it end to end to the
infix `[12, 7, 13]` of `[11, 12, 7, 13]`. -/
example : IsAlignment [(some 12, some 12), (none, some 7), (some 13, some 13)]
    (fragment qNum 2 1) [12, 7, 13] := by
  unfold IsAlignment
  decide

example : ∃ A₁ A₂ A₃ : Alignment ℕ, align₁ = A₁ ++ A₂ ++ A₃ ∧
    IsAlignment A₂ (fragment qNum 2 1) (A₂.filterMap Prod.snd) ∧
    A₂.filterMap Prod.snd <:+: [11, 12, 7, 13] := by
  have hA : IsAlignment align₁ ((qNum.drop 1).take 4) [11, 12, 7, 13] := by
    unfold IsAlignment align₁ qNum
    decide
  exact exists_isAlignment_fragment hA (by decide : 1 ∈ containedFragments 2 1 4)

/-! ### Merging -/

/-- Hit positions: `5, 7, 7, 12, 9` for the fragments `0, …, 4`. -/
def pos₁ : ℕ → ℕ
  | 0 => 5
  | 1 => 7
  | 2 => 7
  | 3 => 12
  | 4 => 9
  | _ => 0

/-- The hits of the fragments `0, …, 3` are merged for `l₀ = 5`: the positions repeat once and
the last gap is exactly `5`. -/
example : IsMergeableRun pos₁ 5 0 3 := by
  unfold IsMergeableRun
  decide

example : IsMergeableRun pos₁ 5 1 3 := by
  unfold IsMergeableRun
  decide

/-- The last gap `12 - 7 = 5` exceeds `l₀ = 4`. -/
example : ¬IsMergeableRun pos₁ 4 0 3 := by
  unfold IsMergeableRun
  decide

/-- The first gap `7 - 5 = 2` exceeds `l₀ = 1`. -/
example : ¬IsMergeableRun pos₁ 1 0 2 := by
  unfold IsMergeableRun
  decide

/-- The position decreases from `12` to `9` at the fragment `4`. -/
example : ¬IsMergeableRun pos₁ 5 0 4 := by
  unfold IsMergeableRun
  decide

/-- A single hit is a mergeable run. -/
example : IsMergeableRun pos₁ 0 4 4 := by
  unfold IsMergeableRun
  decide

/-- Identity estimates `9 / 10, 4 / 5, 7 / 10` for the fragments `1, 2, 3`. -/
noncomputable def ident₁ : ℕ → ℝ
  | 1 => 9 / 10
  | 2 => 4 / 5
  | 3 => 7 / 10
  | _ => 0

/-- The fragments `1, 2` of length `3`: mean `17 / 20` times length `6` is `51 / 10`. -/
example : segmentScore ident₁ 3 1 2 = 51 / 10 := by
  rw [segmentScore, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num),
    Finset.card_pair (by norm_num)]
  norm_num [ident₁]

/-- The fragments `1, 2, 3` of length `2`: mean `4 / 5` times length `6` is `24 / 5`. -/
example : segmentScore ident₁ 2 1 3 = 24 / 5 := by
  rw [segmentScore, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  norm_num [ident₁]

/-- An empty run scores `0`. -/
example : segmentScore ident₁ 3 2 1 = 0 := by
  rw [segmentScore, show Finset.Icc 2 1 = ∅ by decide]
  norm_num

example : segmentScore ident₁ 3 1 2 = 3 * (9 / 10 + 4 / 5) := by
  rw [segmentScore_eq, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  norm_num [ident₁]

end DomainsTest.Biology.ComputationalBiology.FragmentSeedingSensitivity
