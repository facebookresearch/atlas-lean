/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.NestedPooling
import Mathlib.Tactic.Ring

/-! # Tests for nested group testing -/

open Domains.Biology.Epidemiology.NestedPooling

example : IsStrategy [] := by simp [IsStrategy]
example : IsStrategy [24, 6, 2] := by simp [IsStrategy]
example : ¬ IsStrategy [6, 4] := by simp [IsStrategy]
example : ¬ IsStrategy [3, 3] := by simp [IsStrategy]
example : ¬ IsStrategy [0] := by simp [IsStrategy]

example : splits [6, 2] = [(6, 2), (2, 1)] := rfl
example : geometricPools 3 3 = [27, 9, 3] := rfl
example : 4 :: geometricPools 3 0 = [4] := rfl
example : 24 :: geometricPools 2 2 = [24, 6, 2] := rfl

-- Positive individuals in the same pair trigger only one pair of individual tests.
example : testCount [] ({0} : Finset (Fin 1)) = 1 := by decide
example : testCount [6, 2] ∅ = 1 := by decide
example : testCount [6, 2] ({0, 1} : Finset (Fin 6)) = 6 := by decide
example : testCount [6, 2] ({1, 2} : Finset (Fin 6)) = 8 := by decide
example : testCount [6, 2] ({0, 2, 4} : Finset (Fin 6)) = 10 := by decide

example (p : ℝ) : expectedCost p [] = 1 := by
  have h : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  change (∑ s : Finset (Fin 1), p ^ s.card * (1 - p) ^ (1 - s.card) * testCount [] s) /
    (↑(1 : ℕ) : ℝ) = 1
  rw [h]
  simp [testCount, splits]

example (p : ℝ) : expectedCost p [2] = 1 / 2 + (1 - (1 - p) ^ 2) := by
  have h : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have h₀ : testCount [2] (∅ : Finset (Fin 2)) = 1 := by decide
  have h₁ : testCount [2] ({0} : Finset (Fin 2)) = 3 := by decide
  have h₂ : testCount [2] ({1} : Finset (Fin 2)) = 3 := by decide
  have h₃ : testCount [2] ({0, 1} : Finset (Fin 2)) = 3 := by decide
  change (∑ s : Finset (Fin 2), p ^ s.card * (1 - p) ^ (2 - s.card) * testCount [2] s) /
    (↑(2 : ℕ) : ℝ) = _
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [h₀, h₁, h₂, h₃]
  ring
