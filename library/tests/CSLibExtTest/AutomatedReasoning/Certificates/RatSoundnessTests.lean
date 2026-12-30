/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.Certificates.RatSoundness

/-!
# Tests for adding a RAT clause
-/

open Cslib.Logic.LegacyPL

-- A fresh positive unit removes the all-false model of the empty formula.
example : CNF.SatEquivalent [] [[(0, true)]] ∧
    ¬ CNF.LogicallyEquivalent [] [[(0, true)]] := by
  constructor
  · apply CNF.IsRAT.satEquivalent_cons (p := (0, true))
    exact ⟨by decide, by simp⟩
  · intro h
    have := (h (fun _ ↦ false)).mp (CNF.satisfies_nil _)
    simp at this

-- For the negative pivot ¬x, removing both copies of x leaves y. The repeated y
-- in the second input clause becomes a unit, conflicting with the assumption ¬y.
example : let F : CNF := [[(0, true), (1, true), (0, true)], [(1, true), (1, true)]]
    F.SatEquivalent ([(0, false)] :: F) := by
  dsimp only
  apply CNF.IsRAT.satEquivalent_cons (p := (0, false))
  apply CNF.isRAT_iff_checker.mpr
  refine ⟨by decide, fun D hD hbar ↦ ?_⟩
  simp at hD
  rcases hD with rfl | rfl
  · exact .step _ (1, true) (by decide) (.empty _ (by decide))
  · simp at hbar

-- The positive pivot x need not be first. Resolving y ∨ x with ¬x ∨ ¬y gives
-- complementary literals, so the negated units conflict.
example : let F : CNF := [[(0, false), (1, false)]]
    F.SatEquivalent ([(1, true), (0, true)] :: F) := by
  dsimp only
  apply CNF.IsRAT.satEquivalent_cons (p := (0, true))
  apply CNF.isRAT_iff_resolvent.mpr
  refine ⟨by decide, fun D hD _ ↦ ?_⟩
  obtain rfl := List.mem_singleton.mp hD
  exact .step _ (1, false) (by decide) (.empty _ (by decide))

-- The formula may already contain the added clause and may be unsatisfiable.
example : let F : CNF := [[(0, false)], []]
    F.SatEquivalent ([(0, false)] :: F) := by
  dsimp only
  apply CNF.IsRAT.satEquivalent_cons (p := (0, false))
  exact ⟨by decide, by simp⟩
