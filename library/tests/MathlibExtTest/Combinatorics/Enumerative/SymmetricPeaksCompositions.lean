/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositions

/-! # Tests for symmetric peaks and valleys in compositions -/

open MetaMathlibExt

-- Two overlapping valleys of depth three share an outer part and enclose a peak.
example : symmetricValleyDepthSum [4, 1, 4, 1, 4] = 6 ∧
    symmetricValleyCount [4, 1, 4, 1, 4] = 2 ∧ symmetricPeakCount [4, 1, 4, 1, 4] = 1 ∧
    symmetricPeakHeightSum [4, 1, 4, 1, 4] = 3 := by decide

-- Unequal outer parts give no symmetric valley, even with a strict middle minimum.
example : symmetricValleyDepthSum [3, 1, 2] = 0 := by decide

-- The index interval is empty for zero.
example : ∑ c ∈ Finset.univ.filter (fun c : Composition 0 => c.length = 3),
    symmetricValleyDepthSum c.blocks = 0 := by
  rw [symmetricValleyDepthSum_compositions_length_three]
  decide

-- At six, the interval contains one middle part, but parity excludes it.
example : ∑ c ∈ Finset.univ.filter (fun c : Composition 6 => c.length = 3),
    symmetricValleyDepthSum c.blocks = 0 := by
  rw [symmetricValleyDepthSum_compositions_length_three]
  decide

-- At eleven, [5, 1, 5] and [4, 3, 4] contribute four and one.
example : ∑ c ∈ Finset.univ.filter (fun c : Composition 11 => c.length = 3),
    symmetricValleyDepthSum c.blocks = 5 := by
  rw [symmetricValleyDepthSum_compositions_length_three]
  decide

section FixedLength

open Finset

private def testComposition (xs : List ℕ) (h : xs.all (0 < ·) = true := by decide) :
    Composition xs.sum :=
  ⟨xs, fun hi => of_decide_eq_true (List.all_eq_true.mp h _ hi), rfl⟩

-- The four placements of a single 2; only the middle two contribute, each by one.
example : ∑ c ∈ univ.filter (fun c : Composition 5 => c.length = 4),
    symmetricPeakHeightSum c.blocks = 2 := by
  let cs : Finset (Composition 5) :=
    {testComposition [2, 1, 1, 1], testComposition [1, 2, 1, 1],
     testComposition [1, 1, 2, 1], testComposition [1, 1, 1, 2]}
  have hs : cs ⊆ univ.filter (fun c : Composition 5 => c.length = 4) := by
    simp [cs, insert_subset_iff, singleton_subset_iff, testComposition, Composition.length]
  have hc : (univ.filter (fun c : Composition 5 => c.length = 4)).card ≤ cs.card := by
    decide +kernel
  rw [← eq_of_subset_of_card_le hs hc]
  simp only [symmetricPeakHeightSum_eq_sum_drop]
  decide +kernel

-- At n = k all parts must be 1, so neither starting position contributes.
example : ∑ c ∈ univ.filter (fun c : Composition 4 => c.length = 4),
    symmetricPeakHeightSum c.blocks = 0 := by
  apply sum_eq_zero
  intro c hc
  rw [Composition.eq_ones_iff_length.mpr (mem_filter.mp hc).2, Composition.ones_blocks,
    symmetricPeakHeightSum_eq_sum_drop]
  decide

-- The five placements of a 3 contribute six in total; the ten placements of two 2s
-- contribute another six, including two from [1, 2, 1, 2, 1].
example : ∑ c ∈ univ.filter (fun c : Composition 7 => c.length = 5),
    symmetricPeakHeightSum c.blocks = 12 := by
  let cs : Finset (Composition 7) :=
    {testComposition [3, 1, 1, 1, 1], testComposition [1, 3, 1, 1, 1],
     testComposition [1, 1, 3, 1, 1], testComposition [1, 1, 1, 3, 1],
     testComposition [1, 1, 1, 1, 3], testComposition [2, 2, 1, 1, 1],
     testComposition [2, 1, 2, 1, 1], testComposition [2, 1, 1, 2, 1],
     testComposition [2, 1, 1, 1, 2], testComposition [1, 2, 2, 1, 1],
     testComposition [1, 2, 1, 2, 1], testComposition [1, 2, 1, 1, 2],
     testComposition [1, 1, 2, 2, 1], testComposition [1, 1, 2, 1, 2],
     testComposition [1, 1, 1, 2, 2]}
  have hs : cs ⊆ univ.filter (fun c : Composition 7 => c.length = 5) := by
    simp [cs, insert_subset_iff, singleton_subset_iff, testComposition, Composition.length]
  have hc : (univ.filter (fun c : Composition 7 => c.length = 5)).card ≤ cs.card := by
    decide +kernel
  rw [← eq_of_subset_of_card_le hs hc]
  simp only [symmetricPeakHeightSum_eq_sum_drop]
  decide +kernel

example : (4 - 2) * ∑ m ∈ Icc 2 (5 - 4 + 1),
    ∑ b ∈ Icc 1 (min (m - 1) ((5 - m - 4 + 3) / 2)),
      (5 - 2 * b - m - 1).choose (4 - 4) * (m - b) = 2 := by decide

example : (4 - 2) * ∑ m ∈ Icc 2 (4 - 4 + 1),
    ∑ b ∈ Icc 1 (min (m - 1) ((4 - m - 4 + 3) / 2)),
      (4 - 2 * b - m - 1).choose (4 - 4) * (m - b) = 0 := by decide

-- With k = 5 the formula chooses one cut, and the binomial coefficient can exceed one.
example : (5 - 2) * ∑ m ∈ Icc 2 (7 - 5 + 1),
    ∑ b ∈ Icc 1 (min (m - 1) ((7 - m - 5 + 3) / 2)),
      (7 - 2 * b - m - 1).choose (5 - 4) * (m - b) = 12 := by decide

-- Weight one also counts [1, 1, 1], which is neither a peak nor a valley: each of the four
-- placements of a single 2 has exactly one triple with equal outer parts.
example : ∑ c ∈ univ.filter (fun c : Composition 5 => c.length = 4),
    ∑ i ∈ range (c.blocks.length - 2),
      (match c.blocks.drop i with
      | b :: _ :: b' :: _ => if b = b' then 1 else 0
      | _ => 0) = 4 :=
  (sum_symmetricTriple_compositions_length (fun _ _ => 1) 5 4 (by decide)).trans (by decide)

example : ∑ c ∈ univ.filter (fun c : Composition 6 => c.length = 4),
    symmetricPeakHeightSum c.blocks = 6 := by
  rw [symmetricPeakHeightSum_compositions_length 6 4 (by decide)]
  decide

end FixedLength
