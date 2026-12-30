/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.AdjacentBordaClones
import Mathlib.Tactic

open MathlibExt.GameTheory.AdjacentBordaClones

example : let S := 9; let A := 12; S + (5 + 1) / 2 ≤ A ∧ ¬S + 5 ≤ A := by decide

-- A strict ballot on `Option (Fin 2)`: `some 0` above the original candidate `none`,
-- which is above `some 1`.
private def rank : Option (Fin 2) → ℕ
  | some 0 => 0 | none => 1 | some 1 => 2
private def ballot (x y : Option (Fin 2)) : Bool := decide (rank x < rank y)

example : score ballot none = 1 ∧ score ballot (some 0) = 2 ∧ score ballot (some 1) = 0 := by
  decide
-- After cloning with the first twin higher: the twins score 2 and 1, the outsider above the
-- original gains one point, and the outsider below gains none.
example : score (twins ballot true) (.inl true) = 2 ∧ score (twins ballot true) (.inl false) = 1 ∧
    score (twins ballot true) (.inr 0) = 3 ∧ score (twins ballot true) (.inr 1) = 0 := by
  decide
example : score (twins ballot true) (.inl true) = score ballot none + 1 :=
  by simpa using ((score_change ballot (by decide) true).2 true)
-- `outsider` on five ballots: totals 9 and 12 pass the possible test but not the guaranteed one.
example : (∃ F : Finset (Fin 5), 9 + F.card ≤ 12 ∧ 9 + (5 - F.card) ≤ 12) ∧
    ¬ ∀ F : Finset (Fin 5), 9 + F.card ≤ 12 ∧ 9 + (5 - F.card) ≤ 12 := by
  have h := outsider (V := Fin 5) 9 12
  simp only [Fintype.card_fin] at h
  exact ⟨h.1.2 (by norm_num), fun hall => absurd (h.2.1 hall) (by norm_num)⟩
