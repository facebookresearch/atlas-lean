/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OlympicGamesGoldGamePPositions
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the gold game

Check the first candidates `F_3`, `F_5`, `F_7`, compute legal moves at small heap sizes from the
public move rules, read off membership of `0`, `2`, `5` and `13` from the defining hypothesis, and
derive non-membership of `1`, `3` and `4` and absorption at heap `3` from the P-position theorem.
-/

namespace MathlibExtTest.NumberTheory.OlympicGamesGoldGamePPositions

open MetaMathlibExt

local notation "φ" => Real.goldenRatio

private theorem goldenRatio_bounds : (3 : ℝ) / 2 < φ ∧ φ < 5 / 3 := by
  have h1 : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 5 < 7 / 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · show (3 : ℝ) / 2 < (1 + Real.sqrt 5) / 2
    linarith
  · show (1 + Real.sqrt 5) / 2 < (5 : ℝ) / 3
    linarith

private theorem phi_values : beattySeq φ 1 = 1 ∧ beattySeq φ 2 = 3 ∧ beattySeq φ 3 = 4 := by
  obtain ⟨h1, h2⟩ := goldenRatio_bounds
  refine ⟨?_, ?_, ?_⟩ <;> rw [beattySeq, Int.floor_eq_iff] <;> push_cast <;>
    constructor <;> linarith

private theorem one_add_phi_values : beattySeq (1 + φ) 1 = 2 ∧ beattySeq (1 + φ) 2 = 5 := by
  obtain ⟨h1, h2⟩ := goldenRatio_bounds
  refine ⟨?_, ?_⟩ <;> rw [beattySeq, Int.floor_eq_iff] <;> push_cast <;>
    constructor <;> linarith

example : Nat.fib 3 = 2 ∧ Nat.fib 5 = 5 ∧ Nat.fib 7 = 13 := by decide

-- `F_1 = 1 = ⌊φ⌋` is excluded from the P-positions: heap 1 is removed whole.
example : beattyOctalMove φ (1 + φ) 1 0 :=
  beattyOctalMove_zero_iff.mpr ⟨by decide, 1, by decide, phi_values.1⟩

-- The first positive P-position is terminal: no move leaves heap 2.
example (m : ℕ) : ¬beattyOctalMove φ (1 + φ) 2 m := by
  intro h
  obtain ⟨h1, h2⟩ := goldenRatio_bounds
  have hm := beattyOctalMove_lt h
  interval_cases m
  · obtain ⟨k, hk, hkk⟩ := (beattyOctalMove_zero_iff.mp h).2
    rw [beattySeq, Int.floor_eq_iff] at hkk
    push_cast at hkk
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · push_cast at hkk
      linarith [hkk.1]
    · have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      nlinarith [hkk.2]
  · obtain ⟨k, hk, hkk⟩ := ((beattyOctalMove_pos_iff one_pos).mp h).2
    rw [beattySeq, Int.floor_eq_iff] at hkk
    push_cast at hkk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [hkk.2]

-- Legal moves used below: heaps 3 and 4 are removed whole, and 2 tokens leave heaps 5 and 7.
example : beattyOctalMove φ (1 + φ) 3 0 :=
  beattyOctalMove_zero_iff.mpr ⟨by decide, 2, by decide, phi_values.2.1⟩

example : beattyOctalMove φ (1 + φ) 4 0 :=
  beattyOctalMove_zero_iff.mpr ⟨by decide, 3, by decide, phi_values.2.2⟩

example : beattyOctalMove φ (1 + φ) 5 3 :=
  (beattyOctalMove_pos_iff (by decide)).mpr ⟨by decide, 1, by decide, one_add_phi_values.1⟩

example : beattyOctalMove φ (1 + φ) 7 5 :=
  (beattyOctalMove_pos_iff (by decide)).mpr ⟨by decide, 1, by decide, one_add_phi_values.1⟩

example (P : Set ℕ) (hP : ∀ x, x ∈ P ↔ x = 0 ∨ ∃ k, 1 ≤ k ∧ x = Nat.fib (2 * k + 1)) :
    0 ∈ P ∧ 2 ∈ P ∧ 5 ∈ P ∧ 13 ∈ P :=
  ⟨(hP 0).mpr (Or.inl rfl), (hP 2).mpr (Or.inr ⟨1, le_rfl, rfl⟩),
    (hP 5).mpr (Or.inr ⟨2, by decide, rfl⟩), (hP 13).mpr (Or.inr ⟨3, by decide, rfl⟩)⟩

-- Stability with the move from heap 1 to the empty heap forces heap 1 out of the P-positions.
example (P : Set ℕ) (hP : ∀ x, x ∈ P ↔ x = 0 ∨ ∃ k, 1 ≤ k ∧ x = Nat.fib (2 * k + 1)) :
    1 ∉ P := fun h1 =>
  (goldGame_pPositions P hP).1 1 0 h1
    (beattyOctalMove_zero_iff.mpr ⟨by decide, 1, by decide, phi_values.1⟩)
    ((hP 0).mpr (Or.inl rfl))

-- Stability at heap 5 forces heap 3 out of the P-positions.
example (P : Set ℕ) (hP : ∀ x, x ∈ P ↔ x = 0 ∨ ∃ k, 1 ≤ k ∧ x = Nat.fib (2 * k + 1)) :
    3 ∉ P :=
  (goldGame_pPositions P hP).1 5 3 ((hP 5).mpr (Or.inr ⟨2, by decide, rfl⟩))
    ((beattyOctalMove_pos_iff (by decide)).mpr ⟨by decide, 1, by decide, one_add_phi_values.1⟩)

-- Stability with the move from heap 4 to the empty heap forces heap 4 out of the P-positions.
example (P : Set ℕ) (hP : ∀ x, x ∈ P ↔ x = 0 ∨ ∃ k, 1 ≤ k ∧ x = Nat.fib (2 * k + 1)) :
    4 ∉ P := fun h4 =>
  (goldGame_pPositions P hP).1 4 0 h4
    (beattyOctalMove_zero_iff.mpr ⟨by decide, 3, by decide, phi_values.2.2⟩)
    ((hP 0).mpr (Or.inl rfl))

-- Absorption at heap 3: some move reaches the P-positions.
example (P : Set ℕ) (hP : ∀ x, x ∈ P ↔ x = 0 ∨ ∃ k, 1 ≤ k ∧ x = Nat.fib (2 * k + 1)) :
    ∃ y, beattyOctalMove φ (1 + φ) 3 y ∧ y ∈ P := by
  have h3 : 3 ∉ P :=
    (goldGame_pPositions P hP).1 5 3 ((hP 5).mpr (Or.inr ⟨2, by decide, rfl⟩))
      ((beattyOctalMove_pos_iff (by decide)).mpr ⟨by decide, 1, by decide, one_add_phi_values.1⟩)
  exact (goldGame_pPositions P hP).2 3 h3

end MathlibExtTest.NumberTheory.OlympicGamesGoldGamePPositions
