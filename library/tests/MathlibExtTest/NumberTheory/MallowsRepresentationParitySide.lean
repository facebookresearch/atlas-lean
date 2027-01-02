/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationParitySide

/-! # Tests for the side and parity of a Stern–Brocot fraction -/

namespace MetaMathlibExt

variable {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hirr : Irrational α) (j : ℕ)

include hα hirr

-- Read the paper's two side equivalences from existence and the universal implications.
example :
    let q := mallowsQ (sternBrocotRep α) j
    let f := sternBrocotFrac α j
    ((∃ w, f = (mallowsLabel w).1) ↔ q = .OL ∨ q = .EL) ∧
      ((∃ w, f = (mallowsLabel w).2) ↔ q = .OR ∨ q = .ER) := by
  obtain ⟨_, ⟨u, hu⟩, hs⟩ := sternBrocotFrac_parity_side α hα hirr j
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩
    exact (hs w).1 hw
  · intro hq
    rcases hu with h | h
    · exact ⟨u, h⟩
    · have := (hs u).2 h
      grind
  · rintro ⟨w, hw⟩
    exact (hs w).2 hw
  · intro hq
    rcases hu with h | h
    · have := (hs u).1 h
      grind
    · exact ⟨u, h⟩

-- An even numerator can occur on the left: use the label of the middle child.
example (h : sternBrocotFrac α j = (4, 7)) : mallowsQ (sternBrocotRep α) j = .EL := by
  obtain ⟨hp, _, hs⟩ := sternBrocotFrac_parity_side α hα hirr j
  rcases (hs [.M]).1 h with ho | he
  · have hodd := hp.mpr (Or.inl ho)
    rw [h, Nat.odd_iff] at hodd
    contradiction
  · exact he

end MetaMathlibExt
