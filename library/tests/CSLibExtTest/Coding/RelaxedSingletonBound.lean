/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.RelaxedSingletonBound

/-! # Tests for list recovery and relaxed generalized Singleton bounds -/

-- The relaxed radius takes the expected value and limit; for words of length two, list recovery
-- with lists of size one at radius one half is list decoding from one error; a code with a single
-- word attains the relaxed bound, folding parameter one allows only list size one, and two words
-- at distance one are too close for list size one.

namespace Cslib.CodingTheory

open MathlibExt.Combinatorics.Coding.ListDecoding (IsListDecodable)

/-- For folding parameter two, list size one and rate one quarter the relaxed radius is
three eighths. -/
example : relaxedSingletonRadius 2 ⟨1, by norm_num, by norm_num⟩ (1 / 4) = 3 / 8 := by
  rw [relaxedSingletonRadius_def]
  norm_num

/-- For list size one and rate one half the relaxed radius tends to one quarter. -/
example : Filter.Tendsto (fun s : Set.Ici 1 => relaxedSingletonRadius s ⟨1, le_rfl, s.2⟩ (1 / 2))
    Filter.atTop (nhds (1 / 4)) := by
  have h := tendsto_relaxedSingletonRadius 1 le_rfl (1 / 2)
  norm_num at h
  exact h

/-- For words of length two, list recovery with lists of size one at radius one half is list
decoding from one error. -/
example (C : Finset (Fin 2 → Bool)) (L : ℕ) :
    IsListRecoverable C (1 / 2) 1 L ↔ IsListDecodable C 1 L := by
  have h := isListRecoverable_one_iff_isListDecodable C (by norm_num : (0 : ℝ) ≤ 1 / 2) L
  norm_num at h
  exact h

/-- A code with a single word attains the relaxed bound for list size one. -/
example : AttainsRelaxedSingletonBound ({fun _ _ => 0} : Finset (Fin 2 → Fin 1 → ZMod 2)) 0
    ⟨1, le_rfl, le_rfl⟩ :=
  (attainsRelaxedSingletonBound_iff _ _ _).mpr fun _ => (Finset.card_filter_le _ _).trans (by simp)

/-- Folding parameter one allows only list size one. -/
example (L : Set.Icc 1 1) : (L : ℕ) = 1 :=
  le_antisymm L.2.2 L.2.1

/-- At rate zero the relaxed radius for folding parameter one and list size one is one half, so
words of length two are decoded from one error, and two words at distance one fall in a single
ball. -/
example : ¬AttainsRelaxedSingletonBound
    ({fun _ _ => 0, fun i _ => if i = 0 then 0 else 1} : Finset (Fin 2 → Fin 1 → ZMod 2)) 0
    ⟨1, le_rfl, le_rfl⟩ := by
  rw [attainsRelaxedSingletonBound_iff]
  intro h
  have hr : ⌊relaxedSingletonRadius 1 ⟨1, le_rfl, le_rfl⟩
      (((0 : ℕ) : ℝ) / ((1 : ℕ) * (2 : ℕ))) * (2 : ℕ)⌋₊ = 1 := by
    rw [relaxedSingletonRadius_def]
    norm_num
  have h0 := h fun _ _ => 0
  rw [hr] at h0
  revert h0
  decide

end Cslib.CodingTheory
