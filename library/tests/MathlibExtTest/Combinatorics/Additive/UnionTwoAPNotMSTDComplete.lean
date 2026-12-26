/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDComplete
import Mathlib.Tactic.IntervalCases

/-! # Tests for `UnionTwoAPNotMSTDComplete` -/

namespace MathlibExtTest.Combinatorics.Additive.UnionTwoAPNotMSTDComplete

open MetaMathlibExt
open scoped Pointwise

/-- Positive test for `not_isMSTDSet_intervalAP_nat_of_le_sub_one`: `I_4 ∪ J(2, 3, 2)`. -/
example : ¬ IsMSTDSet (realIntervalSet 4 ∪ realAPSet (2 : ℝ) 3 (2 : ℝ)) :=
  not_isMSTDSet_intervalAP_nat_of_le_sub_one 4 3 2 2 (by decide) (by decide) (by decide)
    (by decide)

/-- Positive test for `not_isMSTDSet_intervalAP_nat_of_le_sub_one` with large step `d ≥ n`. -/
example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (1 : ℝ) 2 (5 : ℝ)) := by
  simpa using not_isMSTDSet_intervalAP_nat_of_le_sub_one 3 2 5 1 (by decide) (by decide)
    (by decide) (by decide)

/-- Positive test for `not_isMSTDSet_union_two_ap_overlap` with coprime denominators
(`q₁ = 3, q₂ = 2`). -/
example : ¬ IsMSTDSet (realAPSet (1 : ℝ) 3 2 ∪ realAPSet (11 / 3 : ℝ) 2 3) := by
  refine not_isMSTDSet_union_two_ap_overlap 1 (11 / 3) 2 3 3 2 (by norm_num)
    1 1 1 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · rintro ⟨h, _⟩; revert h; decide
  · rintro ⟨h, _⟩; revert h; decide

/-- Positive test for `not_isMSTDSet_union_two_ap_overlap` with `q₁ = 1, q₂ = 3` (rational step
starting inside the interval). -/
example : ¬ IsMSTDSet (realAPSet (0 : ℝ) 3 1 ∪ realAPSet (1 : ℝ) 3 (2 / 3)) := by
  refine not_isMSTDSet_union_two_ap_overlap 0 1 1 (2 / 3) 3 3 (by norm_num)
    0 0 1 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · rintro ⟨h, _⟩; revert h; decide
  · rintro ⟨h, _⟩; revert h; decide

/-- Positive test for `not_isMSTDSet_union_two_ap_overlap` with `gcd(q₁, q₂) > 1` in the
boundary range `(m₁ - 1) d₁ ≤ d₂ ≤ m₁ d₁`. -/
example : ¬ IsMSTDSet (realAPSet (0 : ℝ) 2 1 ∪ realAPSet (1 / 2 : ℝ) 2 (3 / 2)) := by
  refine not_isMSTDSet_union_two_ap_overlap 0 (1 / 2) 1 (3 / 2) 2 2 (by norm_num)
    0 1 1 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · rintro ⟨_, _, h⟩; norm_num at h
  · rintro ⟨_, h, _⟩; revert h; decide

private def conwaySet : Finset ℤ := {0, 2, 3, 4, 7, 11, 12, 14}

/-- Negative boundary test: the 8-element Conway/Hegarty set `{0, 2, 3, 4, 7, 11, 12, 14}` is an
MSTD set (`|S + S| = 26 > 25 = |S - S|`), showing that the two-progression hypothesis in
`not_isMSTDSet_intervalAP_nat_of_le_sub_one` and `not_isMSTDSet_union_two_ap_overlap` cannot be
dropped to arbitrary finite subsets of `ℝ`. -/
example : IsMSTDSet (conwaySet.image ((↑) : ℤ → ℝ)) := by
  classical
  have hadd : (conwaySet.image ((↑) : ℤ → ℝ)) + (conwaySet.image ((↑) : ℤ → ℝ)) =
      (conwaySet + conwaySet).image ((↑) : ℤ → ℝ) := by
    ext z
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Int.cast_add a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : ℝ), ⟨a, ha, rfl⟩, (b : ℝ), ⟨b, hb, rfl⟩, (Int.cast_add a b).symm⟩
  have hsub : (conwaySet.image ((↑) : ℤ → ℝ)) - (conwaySet.image ((↑) : ℤ → ℝ)) =
      (conwaySet - conwaySet).image ((↑) : ℤ → ℝ) := by
    ext z
    simp only [Finset.mem_sub, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, Int.cast_sub a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : ℝ), ⟨a, ha, rfl⟩, (b : ℝ), ⟨b, hb, rfl⟩, (Int.cast_sub a b).symm⟩
  unfold IsMSTDSet
  rw [hadd, hsub, Finset.card_image_of_injective _ Int.cast_injective,
    Finset.card_image_of_injective _ Int.cast_injective]
  have hS_sub : conwaySet - conwaySet ⊆
      ((((Finset.Icc (-14 : ℤ) 14).erase 13).erase (-13)).erase 6).erase (-6) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hz
    simp only [conwaySet, Finset.mem_insert, Finset.mem_singleton] at ha hb
    simp only [Finset.mem_erase, Finset.mem_Icc]
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      omega
  have hD_le : (conwaySet - conwaySet).card ≤ 25 := by
    refine (Finset.card_le_card hS_sub).trans ?_
    rw [Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (by simp),
      Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (by simp), Int.card_Icc]
    omega
  have h0 : (0 : ℤ) ∈ conwaySet := by simp [conwaySet]
  have h2 : (2 : ℤ) ∈ conwaySet := by simp [conwaySet]
  have h3 : (3 : ℤ) ∈ conwaySet := by simp [conwaySet]
  have h4 : (4 : ℤ) ∈ conwaySet := by simp [conwaySet]
  have h7 : (7 : ℤ) ∈ conwaySet := by simp [conwaySet]
  have h11 : (11 : ℤ) ∈ conwaySet := by simp [conwaySet]
  have h12 : (12 : ℤ) ∈ conwaySet := by simp [conwaySet]
  have h14 : (14 : ℤ) ∈ conwaySet := by simp [conwaySet]
  have hmem {a b c : ℤ} (ha : a ∈ conwaySet) (hb : b ∈ conwaySet) (hc : a + b = c) :
      c ∈ conwaySet + conwaySet := Finset.mem_add.mpr ⟨a, ha, b, hb, hc⟩
  let T : Finset ℤ := (((Finset.Icc (0 : ℤ) 28).erase 1).erase 20).erase 27
  have hT_sub : T ⊆ conwaySet + conwaySet := by
    intro z hz
    simp only [T, Finset.mem_erase, Finset.mem_Icc] at hz
    obtain ⟨h27, h20, h1, hlo, hhi⟩ := hz
    interval_cases z
    · exact hmem h0 h0 rfl
    · exact absurd rfl h1
    · exact hmem h0 h2 rfl
    · exact hmem h0 h3 rfl
    · exact hmem h0 h4 rfl
    · exact hmem h2 h3 rfl
    · exact hmem h2 h4 rfl
    · exact hmem h0 h7 rfl
    · exact hmem h4 h4 rfl
    · exact hmem h2 h7 rfl
    · exact hmem h3 h7 rfl
    · exact hmem h0 h11 rfl
    · exact hmem h0 h12 rfl
    · exact hmem h2 h11 rfl
    · exact hmem h0 h14 rfl
    · exact hmem h3 h12 rfl
    · exact hmem h2 h14 rfl
    · exact hmem h3 h14 rfl
    · exact hmem h4 h14 rfl
    · exact hmem h7 h12 rfl
    · exact absurd rfl h20
    · exact hmem h7 h14 rfl
    · exact hmem h11 h11 rfl
    · exact hmem h11 h12 rfl
    · exact hmem h12 h12 rfl
    · exact hmem h11 h14 rfl
    · exact hmem h12 h14 rfl
    · exact absurd rfl h27
    · exact hmem h14 h14 rfl
  have hS_ge : 26 ≤ (conwaySet + conwaySet).card := by
    refine le_trans ?_ (Finset.card_le_card hT_sub)
    dsimp only [T]
    rw [Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (by simp),
      Finset.card_erase_of_mem (by simp), Int.card_Icc]
    omega
  omega

end MathlibExtTest.Combinatorics.Additive.UnionTwoAPNotMSTDComplete
