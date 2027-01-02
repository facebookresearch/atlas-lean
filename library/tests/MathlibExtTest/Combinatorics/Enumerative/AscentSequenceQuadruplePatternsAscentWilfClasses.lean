/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsAscentWilfClasses

/-!
# Tests for the Wilf classes of quadruples of patterns

There are 715 quadruples but only 74 counting sequences, so two different quadruples are avoided
by equally many ascent sequences of every length.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsAscentWilfClasses

open MetaMathlibExt

example : ((fun P : Finset (List ℕ) => fun n : ℕ => (ascentAvoiders P n).ncard) ''
    ↑(lengthThreePatterns.powersetCard 4)).ncard = 74 :=
  ascent_wilf_classes_quadruples

example : (lengthThreePatterns.powersetCard 4).card = 715 := by
  rw [Finset.card_powersetCard, card_lengthThreePatterns]
  decide

example : ∃ P ∈ lengthThreePatterns.powersetCard 4, ∃ Q ∈ lengthThreePatterns.powersetCard 4,
    P ≠ Q ∧ ∀ n, (ascentAvoiders P n).ncard = (ascentAvoiders Q n).ncard := by
  by_contra! h
  have hinj : Set.InjOn (fun P : Finset (List ℕ) => fun n : ℕ => (ascentAvoiders P n).ncard)
      ↑(lengthThreePatterns.powersetCard 4) := by
    intro P hP Q hQ hPQ
    by_contra hne
    obtain ⟨n, hn⟩ := h P hP Q hQ hne
    exact hn (congrFun hPQ n)
  have h1 := hinj.ncard_image
  rw [ascent_wilf_classes_quadruples, Set.ncard_coe_finset, Finset.card_powersetCard,
    card_lengthThreePatterns] at h1
  exact absurd h1 (by decide)

end MathlibExtTest.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsAscentWilfClasses
