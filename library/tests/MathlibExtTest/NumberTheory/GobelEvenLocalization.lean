/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GobelEvenLocalization

/-! # Tests for the even Göbel localization interval -/

open MetaMathlibExt

-- At the smallest admissible prime, only the four seeds straddling the two
-- boundaries need to be evaluated. In particular the criterion then covers 0 and 12.
example (l : ℕ) (he : Even l) (hl : l < 13) :
    0 ≤ padicValRat 13 (gobelSequence 6 l 13) ↔ l < 4 ∨ 10 ≤ l := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb, ha2, hab, hbp, h⟩, _⟩ :=
    gobelSequence_half_pred_unique_even_localization_decomposition 13 (by decide) (by decide)
      le_rfl
  dsimp only at ha hb ha2 hab hbp h
  have hw (i : ℕ) (hi : Even i) (hip : i < 13) :
      gobelResidueWalk 13 i 13 = 0 ∨ gobelResidueWalk 13 i 13 = 13 ↔ i < a ∨ b ≤ i :=
    (gobelSequence_half_pred_congruent_residue_walk 13 i (by decide) (by decide)
      (by omega)).2.symm.trans (h i hi hip)
  have h2 := (hw 2 (by decide) (by decide)).mp (Or.inl (by decide +kernel))
  have h4 := (hw 4 (by decide) (by decide)).not.mp (by decide +kernel)
  have h8 := (hw 8 (by decide) (by decide)).not.mp (by decide +kernel)
  have h10 := (hw 10 (by decide) (by decide)).mp (Or.inr (by decide +kernel))
  rw [Nat.even_iff] at ha hb
  exact (h l he hl).trans (by omega)
