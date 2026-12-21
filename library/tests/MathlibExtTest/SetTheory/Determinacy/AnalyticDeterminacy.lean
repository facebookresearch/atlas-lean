/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Determinacy.AnalyticDeterminacy

/-!
# Tests for analytic determinacy
-/

open MeasureTheory MathlibExt.SetTheory.Determinacy MathlibExt.SetTheory.DeterminacyWanted

universe u

variable {κ : Cardinal.{u}} (hκ : MetaMathlibExt.IsMeasurable κ)

include hκ

-- The empty analytic set is not the range of a self-map of Baire space.
example : IIWins (∅ : Set (ℕ → ℕ)) := by
  rcases determined_of_analyticSet_of_isMeasurable hκ analyticSet_empty with ⟨σ, hσ⟩ | h
  · exact (hσ _ (followsI_play σ (fun _ => 0))).elim
  · exact h

-- On the range of the identity, no strategy for player II can win.
example : IWins (Set.univ : Set (ℕ → ℕ)) := by
  have h := determined_of_analyticSet_of_isMeasurable hκ
    (analyticSet_range_of_polishSpace (continuous_id (X := ℕ → ℕ)))
  rw [Set.range_id] at h
  rcases h with h | ⟨τ, hτ⟩
  · exact h
  · exact (hτ _ (followsII_play (fun _ => 0) τ) (Set.mem_univ _)).elim
