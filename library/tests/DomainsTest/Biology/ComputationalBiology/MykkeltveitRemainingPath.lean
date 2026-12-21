/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.MykkeltveitRemainingPath

/-!
# Tests for Mykkeltveit remaining path bounds

Test both bounds on the canonical binary Mykkeltveit set, and check the conversion from walk
vertices to string length for the upper bound on a three-letter alphabet.
-/

open MetaMathlibExt.UniversalHittingSet
open Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet
open Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes
open WantedExt.Biology.ComputationalBiology.MykkeltveitRemainingPathWanted

-- The binary witness stays strictly below the hitting threshold, with the same constants at
-- both odd and even orders. It is a genuine walk, not just a list of words outside the set.
example : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ W : ℕ, ∀ w ≥ W, ∀ [NeZero w],
    ∃ l : ℕ, a * (w : ℝ) ^ 2 ≤ l ∧ (l : ℝ) < b * (w : ℝ) ^ 3 ∧
      ∃ v : Fin l → Fin w → Fin 2, IsDeBruijnWalk v ∧ ∀ i, v i ∉ mykkeltveitSet 2 w := by
  obtain ⟨a, b, ha, hb, W, h⟩ := mykkeltveitSet_remainingPath_bounds (le_refl 2)
  refine ⟨a, b, ha, hb, max 3 W, ?_⟩
  intro w hw _
  obtain ⟨hall, l, hl, hnot⟩ := h w (le_of_max_le_right hw) _
    (isMykkeltveitSet_mykkeltveitSet (σ := 2) (le_of_max_le_left hw))
  refine ⟨l, hl, lt_of_not_ge (fun hge => hnot (hall l hge)), ?_⟩
  simp only [HitsWalks, Classical.not_forall, not_exists] at hnot
  obtain ⟨v, hv, havoid⟩ := hnot
  exact ⟨v, hv, havoid⟩

-- Lengths count vertices: a walk on l vertices spells l + w - 1 letters.
example : ∃ c : ℝ, 0 < c ∧ ∃ W : ℕ, ∀ w ≥ W, ∀ M : Set (Fin w → Fin 3),
    IsMykkeltveitSet M → ∀ l : ℕ, 0 < l → c * (w : ℝ) ^ 3 ≤ l →
      IsUniversalHittingSet M (l + w - 1) := by
  obtain ⟨_, c, _, hc, W, h⟩ := mykkeltveitSet_remainingPath_bounds (σ := 3) (by decide)
  refine ⟨c, hc, max 1 W, ?_⟩
  intro w hw M hM l hl hlen
  exact (hitsWalks_iff_isUniversalHittingSet (le_of_max_le_left hw) hl M).mp
    ((h w (le_of_max_le_right hw) M hM).1 l hlen)
