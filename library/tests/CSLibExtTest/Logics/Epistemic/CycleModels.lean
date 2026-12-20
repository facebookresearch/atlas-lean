/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.CycleModels
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Ring

/-!
# Tests for the cycle models with alternating agents

Checks of `Cslib.Epistemic.cycleModel`:

* both accessibility relations are equivalence relations;
* agent $B$ links $a_{5n}$ back to $a_1$;
* agent $A$ links $a_1$ and $a_2$, and agent $B$ links $a_2$ and $a_3$;
* the valuation of the atoms $p$ and $q$.
-/

open Cslib Cslib.Epistemic

/-- Both accessibility relations of $C_n$ are equivalence relations, so $C_n$ is an S5 model. -/
example (n : ℕ) (hn : 0 < n) (he : Even n) : (cycleModel n hn he).IsS5 := by
  have hmod : ∀ k, k ≤ 5 * n / 2 →
      2 * k % (5 * n) = 2 * k ∨ (2 * k % (5 * n) = 0 ∧ 2 * k = 5 * n) := by
    intro k hk
    rcases Nat.lt_or_ge (2 * k) (5 * n) with hlt | hge
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · have h2 : 2 * k = 5 * n := by omega
      exact Or.inr ⟨by rw [h2, Nat.mod_self], h2⟩
  intro i
  by_cases hi : i = 0
  · refine ⟨fun w => ?_, fun {w v} h => ?_, fun {w v u} h₁ h₂ => ?_⟩
    · simp only [cycleModel, hi, ↓reduceIte]
      exact Or.inl trivial
    · simp only [cycleModel, hi, ↓reduceIte] at h ⊢
      rcases h with rfl | ⟨k, hk1, hk2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hk1, hk2, Or.inr ⟨h2, h1⟩⟩
      · exact Or.inr ⟨k, hk1, hk2, Or.inl ⟨h2, h1⟩⟩
    · simp only [cycleModel, hi, ↓reduceIte] at h₁ h₂ ⊢
      rcases h₁ with rfl | ⟨k, hk1, hk2, hwv⟩
      · exact h₂
      rcases h₂ with rfl | ⟨k', hk1', hk2', hvu⟩
      · exact Or.inr ⟨k, hk1, hk2, hwv⟩
      left
      apply Fin.ext
      rcases hwv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hvu with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · refine ⟨fun w => ?_, fun {w v} h => ?_, fun {w v u} h₁ h₂ => ?_⟩
    · simp only [cycleModel, hi, ↓reduceIte]
      exact Or.inl trivial
    · simp only [cycleModel, hi, ↓reduceIte] at h ⊢
      rcases h with rfl | ⟨k, hk1, hk2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hk1, hk2, Or.inr ⟨h2, h1⟩⟩
      · exact Or.inr ⟨k, hk1, hk2, Or.inl ⟨h2, h1⟩⟩
    · simp only [cycleModel, hi, ↓reduceIte] at h₁ h₂ ⊢
      rcases h₁ with rfl | ⟨k, hk1, hk2, hwv⟩
      · exact h₂
      rcases h₂ with rfl | ⟨k', hk1', hk2', hvu⟩
      · exact Or.inr ⟨k, hk1, hk2, hwv⟩
      left
      apply Fin.ext
      have hm := hmod k hk2
      have hm' := hmod k' hk2'
      generalize 2 * k % (5 * n) = m at hm hwv
      generalize 2 * k' % (5 * n) = m' at hm' hvu
      rcases hwv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hvu with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- Agent $B$ links $a_{5n}$ back to $a_1$, closing the cycle: the indices are read modulo $5n$. -/
example (n : ℕ) (hn : 0 < n) (he : Even n) :
    (cycleModel n hn he).rel 1 ⟨5 * n - 1, by omega⟩ ⟨0, by omega⟩ := by
  obtain ⟨r, rfl⟩ := he
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [cycleModel, h10, ↓reduceIte]
  refine Or.inr ⟨5 * r, by omega, by omega, Or.inl ⟨by omega, ?_⟩⟩
  have : 2 * (5 * r) = 5 * (r + r) := by ring
  rw [this, Nat.mod_self]

/-- Consecutive worlds are linked alternately: agent $A$ links $a_1$ and $a_2$, and agent $B$
links $a_2$ and $a_3$. -/
example (n : ℕ) (hn : 0 < n) (he : Even n) :
    (cycleModel n hn he).rel 0 ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      (cycleModel n hn he).rel 1 ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [cycleModel, h10, ↓reduceIte]
  refine ⟨Or.inr ⟨1, le_rfl, by omega, Or.inl ⟨rfl, rfl⟩⟩,
    Or.inr ⟨1, le_rfl, by omega, Or.inl ⟨rfl, ?_⟩⟩⟩
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The atom $p$ holds at every world except $a_1$ and $a_{2n+1}$, and the atom $q$ holds exactly
at $a_{4n+1}$. -/
example (n : ℕ) (hn : 0 < n) (he : Even n) (w : Fin (5 * n)) :
    ((cycleModel n hn he).valuation w 0 ↔ w.val ≠ 0 ∧ w.val ≠ 2 * n) ∧
      ((cycleModel n hn he).valuation w 1 ↔ w.val = 4 * n) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [cycleModel, h10, ↓reduceIte]
  exact ⟨trivial, trivial⟩
