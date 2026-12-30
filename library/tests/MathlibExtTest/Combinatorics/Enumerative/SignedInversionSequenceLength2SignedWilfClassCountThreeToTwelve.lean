/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedWilfClassCountThreeToTwelve

/-! # Tests for the signed Wilf classes of sets of three to twelve patterns -/

namespace MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedWilfClassCountThreeToTwelve

open MetaMathlibExt

/-- Among the sizes `3, …, 12`, sets of five patterns have the most classes. -/
example (k : ℕ) (h₃ : 3 ≤ k) (h₁₂ : k ≤ 12) (h₅ : k ≠ 5) :
    signedWilfClassCount k < signedWilfClassCount 5 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := signedWilfClassCount_three_to_twelve
  interval_cases k <;> omega

/-- The classes for the sizes `7, …, 12` are together as many as those for the size `6`. -/
example : ∑ k ∈ Finset.Icc 7 12, signedWilfClassCount k = signedWilfClassCount 6 := by
  obtain ⟨_, _, _, _, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := signedWilfClassCount_three_to_twelve
  have h : Finset.Icc 7 12 = {7, 8, 9, 10, 11, 12} := by decide
  simp [h, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂]

/-- Fewer classes than sets give two different sets with the same counts. -/
private lemma exists_equivalent {k : ℕ} (h : signedWilfClassCount k < Nat.choose 12 k) :
    ∃ B C : Finset SignedPattern2, B.card = k ∧ C.card = k ∧ B ≠ C ∧
      signedInvAvoidCount B = signedInvAvoidCount C := by
  by_contra hne
  have hinj : Set.InjOn (fun B => signedInvAvoidCount B)
      {B : Finset SignedPattern2 | B.card = k} := fun B hB C hC h =>
    by_contra fun hBC => hne ⟨B, C, hB, hC, hBC, h⟩
  have hs : {B : Finset SignedPattern2 | B.card = k} =
      (Finset.powersetCard k Finset.univ : Finset (Finset SignedPattern2)) := by
    ext B
    simp [Finset.mem_powersetCard]
  rw [signedWilfClassCount, hinj.ncard_image, hs, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_univ, card_signedPattern2] at h
  exact lt_irrefl _ h

/-- Two different sets of three patterns are Wilf-equivalent: `93 < 220`. -/
example : ∃ B C : Finset SignedPattern2, B.card = 3 ∧ C.card = 3 ∧ B ≠ C ∧
    signedInvAvoidCount B = signedInvAvoidCount C :=
  exists_equivalent (by rw [signedWilfClassCount_three_to_twelve.1]; decide)

/-- Two different sets of four patterns are Wilf-equivalent: `195 < 495`. -/
example : ∃ B C : Finset SignedPattern2, B.card = 4 ∧ C.card = 4 ∧ B ≠ C ∧
    signedInvAvoidCount B = signedInvAvoidCount C :=
  exists_equivalent (by rw [signedWilfClassCount_three_to_twelve.2.1]; decide)

/-- Two different sets of five patterns are Wilf-equivalent: `240 < 792`. -/
example : ∃ B C : Finset SignedPattern2, B.card = 5 ∧ C.card = 5 ∧ B ≠ C ∧
    signedInvAvoidCount B = signedInvAvoidCount C :=
  exists_equivalent (signedWilfClassCount_three_to_twelve.2.2.2.1.trans_lt (by decide))

/-- Two different sets of eleven patterns are Wilf-equivalent: `3 < 12`. -/
example : ∃ B C : Finset SignedPattern2, B.card = 11 ∧ C.card = 11 ∧ B ≠ C ∧
    signedInvAvoidCount B = signedInvAvoidCount C := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := signedWilfClassCount_three_to_twelve
  exact exists_equivalent (by rw [h]; decide)

end MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedWilfClassCountThreeToTwelve
