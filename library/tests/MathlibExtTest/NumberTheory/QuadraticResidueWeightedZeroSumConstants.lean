/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants

/-! # Tests for quadratic-residue-weighted zero-sum constants -/

namespace MetaMathlibExt

-- Exhaust the 27 triples modulo 3 with weight 1. A consecutive block is also a subsequence.
example (x : Fin 3 → ZMod 3) :
    ∃ s t : Fin 3, s ≤ t ∧ ∃ a : Fin 3 → ZMod 3,
      (∀ i ∈ Finset.Icc s t, ∃ u : ZMod 3, IsUnit u ∧ u ^ 2 = a i) ∧
      ∑ i ∈ Finset.Icc s t, a i * x i = 0 := by
  have h : ∀ y : Fin 3 → ZMod 3, ∃ s t : Fin 3, s ≤ t ∧ ∑ i ∈ Finset.Icc s t, y i = 0 := by
    decide
  obtain ⟨s, t, hst, hsum⟩ := h x
  exact ⟨s, t, hst, fun _ => 1, fun _ _ => ⟨1, isUnit_one, by simp⟩, by simpa using hsum⟩

-- Modulo 3 the only unit square is 1. An all-ones sequence of length at most two
-- has no nonempty weighted zero-sum subsequence, even without the interval condition.
example {k : ℕ} (hk : k ≤ 2) :
    ¬ ∃ I : Finset (Fin k), I.Nonempty ∧ ∃ a : Fin k → ZMod 3,
      (∀ i ∈ I, ∃ u : ZMod 3, IsUnit u ∧ u ^ 2 = a i) ∧ ∑ i ∈ I, a i * 1 = 0 := by
  rintro ⟨I, hI, a, ha, hsum⟩
  have hsquares : ∀ u : ZMod 3, u ≠ 0 → u ^ 2 = 1 := by decide
  have ha1 (i : Fin k) (hi : i ∈ I) : a i = 1 := by
    obtain ⟨u, hu, heq⟩ := ha i hi
    exact heq.symm.trans (hsquares u hu.ne_zero)
  have hcard : (I.card : ZMod 3) = 0 := by
    calc
      (I.card : ZMod 3) = ∑ _ ∈ I, (1 : ZMod 3) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ I, a i * 1 := Finset.sum_congr rfl fun i hi => by simp [ha1 i hi]
      _ = 0 := hsum
  have hpos := hI.card_pos
  have hle : I.card ≤ 2 := (Finset.card_le_univ I).trans (by simpa using hk)
  have hcases : I.card = 1 ∨ I.card = 2 := by omega
  rcases hcases with h | h <;> rw [h] at hcard
  · exact (by decide : (1 : ZMod 3) ≠ 0) hcard
  · exact (by decide : (2 : ZMod 3) ≠ 0) hcard

-- Client of the consecutive forcing property at a different odd prime.
example (x : Fin 3 → ZMod 5) :
    ∃ s t : Fin 3, s ≤ t ∧ ∃ a : Fin 3 → ZMod 5,
      (∀ i ∈ Finset.Icc s t, ∃ u : ZMod 5, IsUnit u ∧ u ^ 2 = a i) ∧
      ∑ i ∈ Finset.Icc s t, a i * x i = 0 :=
  (quadratic_residue_weighted_zero_sum_constants 5 (by decide) (by decide)).1.1.2 x

end MetaMathlibExt
