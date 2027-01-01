/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassCountFour

/-! # Tests for the number of signed Wilf classes of sets of four patterns -/

namespace MetaMathlibExt.SignedWilfClassCountFourTest

open Finset

-- There are 495 sets of four patterns, so some of the 195 classes hold several of them.
example : ∃ B C : Finset SignedPattern2, B.card = 4 ∧ C.card = 4 ∧ B ≠ C ∧
    signedInvAvoidCount B = signedInvAvoidCount C := by
  by_contra! h
  have hinj : Set.InjOn (fun B => signedInvAvoidCount B) {B : Finset SignedPattern2 | B.card = 4} :=
    fun B hB C hC hBC => by_contra fun hne => h B C hB hC hne hBC
  have hcard : {B : Finset SignedPattern2 | B.card = 4}.ncard = 495 := by
    have h : {B : Finset SignedPattern2 | B.card = 4} =
        ((powersetCard 4 univ : Finset (Finset SignedPattern2)) : Set (Finset SignedPattern2)) := by
      ext
      simp
    rw [h, Set.ncard_coe_finset, card_powersetCard, card_univ, card_signedPattern2]
    rfl
  have h4 := signedWilfClassCount_four
  rw [signedWilfClassCount, hinj.ncard_image, hcard] at h4
  exact absurd h4 (by decide)

end MetaMathlibExt.SignedWilfClassCountFourTest
