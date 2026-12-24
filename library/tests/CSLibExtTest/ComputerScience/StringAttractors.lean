/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.StringAttractors

/-!
# Tests for lower bounds on string attractors
-/

namespace CSLibExtTest.ComputerScience.StringAttractors

open MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor
open WantedExt.ComputerScience.StringAttractors

example : ¬ IsStringAttractor [0] ∅ := by
  intro h
  have hpos := (card_le_card_of_isStringAttractor [0] (by decide) ∅ h).1
  exact (by decide : ¬ 1 ≤ (∅ : Finset ℕ).card) hpos

-- Repeating a letter does not increase the distinct-letter bound.
example (Γ : Finset ℕ) (h : IsStringAttractor [7, 0, 7] Γ) : 2 ≤ Γ.card := by
  have hcard := (card_le_card_of_isStringAttractor [7, 0, 7] (by decide) Γ h).2
  rwa [show ([7, 0, 7] : List ℕ).toFinset.card = 2 by decide] at hcard

end CSLibExtTest.ComputerScience.StringAttractors
