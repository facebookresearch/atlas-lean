/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.IntervalMinDEECorrectness

/-! # Boundary cases for greedy estimation with interval MinDEE -/

open Domains.Biology.ComputationalBiology.IntervalMinDEE

variable {n : ℕ} {Rot : Fin n → Type*} {Dih : Fin n → Type*}
  [∀ i, Fintype (Rot i)] [∀ i, Nonempty (Rot i)] (S : ContinuousRotamerSystem Rot Dih)
  {g aStar b : Assignment Rot} (hg : IsMinOn S.energy Set.univ g)
  (ha : IsMinOn S.lowerEnergy Set.univ aStar) {l : List (Assignment Rot)} {k : ℕ}

-- Starting at zero requires no assumption about surviving assignments.
example : ∃ l k b, S.IsAStarSearch 0 l k b := by
  obtain ⟨g, hg⟩ := S.exists_isMinOn_energy
  obtain ⟨a, ha⟩ := S.exists_isMinOn_lowerEnergy
  exact ((S.intervalMinDEE_correct hg ha).2.2.2 0 le_rfl).1

include hg ha in
-- Equality at the stopping threshold is enough to certify the first result.
example {I₀ : ℝ} (h₀ : 0 ≤ I₀) (hb : S.IsAStarSearch I₀ l k b)
    (heq : S.interval b aStar = I₀) : IsMinOn S.energy Set.univ b := by
  rcases ((S.intervalMinDEE_correct hg ha).2.2.2 I₀ h₀).2 l k b hb with h | h
  · exact h.2.2.2
  · exact (h.1.ne heq.symm).elim

include hg ha in
-- If the first pass loses a global minimizer, the second still has a certified result.
example (hb : S.IsAStarSearch 0 l k b) (hlost : g ∉ S.survivors 0) :
    ∃ l' k' c, S.IsAStarSearch (S.interval b aStar) l' k' c ∧ IsMinOn S.energy Set.univ c := by
  rcases ((S.intervalMinDEE_correct hg ha).2.2.2 0 le_rfl).2 l k b hb with h | h
  · exact (hlost h.2.2.1).elim
  · obtain ⟨l', k', c, hc⟩ := h.2.2.1
    exact ⟨l', k', c, hc, h.2.2.2 l' k' c hc⟩

#print axioms ContinuousRotamerSystem.intervalMinDEE_correct
