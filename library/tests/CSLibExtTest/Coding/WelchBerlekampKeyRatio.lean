/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.WelchBerlekampKeyRatio
import Mathlib.Algebra.Field.ZMod

open Polynomial Cslib.CodingTheory.ReedSolomon

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7
private def a (i : Fin 5) : F := (i.val : F) + 1
private def y (i : Fin 5) : F := (a i)⁻¹
private lemma hn (i : Fin 5) : a i ≠ 0 := by revert i; decide +kernel

-- The received word consists of reciprocal values. Two distinct monic quadratic
-- denominators give the same nonpolynomial rational function, even within the length bound.
example : let E₁ := (X : F[X]) * X
    let E₂ := (X : F[X]) * (X + C 1)
    IsKeySolution a 1 2 y X E₁ ∧ IsKeySolution a 1 2 y (X + C 1) E₂ ∧
      ∀ P : F[X], X + C 1 ≠ P * E₂ := by
  intro E₁ E₂
  have hm : (X + C (1 : F)).Monic := monic_X_add_C _
  have hs : IsKeySolution a 1 2 y X E₁ := by
    refine ⟨monic_X.mul monic_X, ?_, ?_, ?_⟩
    · simp [E₁, natDegree_mul]
    · simp [degree_X]
    · intro i; simp [y, E₁, hn]
  have ht : IsKeySolution a 1 2 y (X + C 1) E₂ := by
    refine ⟨monic_X.mul hm, ?_, ?_, ?_⟩
    · rw [show E₂ = _ from rfl, natDegree_mul X_ne_zero hm.ne_zero, natDegree_X,
        natDegree_X_add_C]
    · rw [degree_X_add_C]; decide
    · intro i; simp [y, E₂, hn]
  refine ⟨hs, ht, fun P hp ↦ ?_⟩
  have h := (keyPolynomial_eq_iff (by decide +kernel : Function.Injective a) (by decide) hs ht P).2 hp
  have h' : (1 : F[X]) = P * X := mul_right_cancel₀ X_ne_zero (by simpa [E₁, mul_assoc] using h)
  have hz := congrArg (eval (0 : F)) h'
  simp at hz

-- With just two nodes the condition 2e+k≤n fails. Both locators mask one received
-- position, but their rational functions differ (one and zero).
example : let α : Fin 2 → F := ![0, 1]
    IsKeySolution α 1 1 α (X : F[X]) X ∧ IsKeySolution α 1 1 α 0 (X - C 1) ∧
      X * (X - C 1) ≠ (0 : F[X]) * X := by
  intro α
  refine ⟨⟨monic_X, natDegree_X, by simp, ?_⟩,
    ⟨monic_X_sub_C _, natDegree_X_sub_C _, by rw [degree_zero]; exact WithBot.bot_lt_coe _, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [α]
  · intro i; fin_cases i <;> simp [α]
  · simpa using mul_ne_zero (X_ne_zero (R := F)) (monic_X_sub_C (1 : F)).ne_zero
