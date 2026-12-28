/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CalculationSolitaireCalculationSolitaireMemNP
import Mathlib.Tactic.IntervalCases

/-!
# Generalized Calculation Solitaire verifier tests

The solvable position uses all three kinds of move. The blocked position uses the same deck
but has an empty stock and the wrong card on top of its only tableau pile.
-/

namespace CSLibExtTest.Complexity.NPComplete.CalculationSolitaireCalculationSolitaireMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.CalculationSolitaire

private def solvable : CalculationSolitaireInstance := (5, [3], [[]], [5, 4])

private def blocked : CalculationSolitaireInstance := (5, [3], [[5, 4]], [])

private theorem solvable_yes : calculationSolitaireDec (bitEncode solvable) = true := by
  have hw : WellFormed solvable := by
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_⟩
    · simp [solvable]
    · simp [solvable]
    · intro r hr hr'
      change 1 ≤ r at hr
      change r ≤ 5 at hr'
      interval_cases r <;> decide
  have h₁ : Step 5 solvable.2 ([3], [[5]], [4]) :=
    Or.inr (Or.inl ⟨5, [4], 0, [], rfl, rfl, rfl⟩)
  have h₂ : Step 5 ([3], [[5]], [4]) ([4], [[5]], []) :=
    Or.inl ⟨4, [], 0, 3, rfl, rfl, by decide, rfl, rfl⟩
  have h₃ : Step 5 ([4], [[5]], []) ([5], [[]], []) :=
    Or.inr (Or.inr ⟨5, [], 0, 0, 4, rfl, rfl, by decide, rfl, rfl⟩)
  have hf : CalculationSolitaireFeasible solvable :=
    ⟨[5], ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃⟩
  simp [calculationSolitaireDec, hw, hf]

private theorem blocked_no : calculationSolitaireDec (bitEncode blocked) = false := by
  have hStep (d : Position) : ¬ Step 5 blocked.2 d := by
    rintro (⟨x, rest, idx, h, hs, _⟩ | ⟨x, rest, j, p, hs, _⟩ |
      ⟨x, p, j, idx, h, hp, hh, hl, hr, _⟩)
    · simp [blocked] at hs
    · simp [blocked] at hs
    · cases j <;> cases idx <;> simp [blocked] at hp hh
      obtain ⟨rfl, rfl⟩ := hp
      subst h
      exact (by decide : 5 ≠ card 5 1 4) hr
  have hnf : ¬ CalculationSolitaireFeasible blocked := by
    rintro ⟨f, hf⟩
    rcases hf.cases_head with he | ⟨_, he, _⟩
    · simp [blocked] at he
    · exact hStep _ he
  simp [calculationSolitaireDec, hnf]

example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode solvable).length ∧ R (bitEncode solvable, w) = true) ∧
    (∀ w, w.length ≤ p.eval (bitEncode blocked).length → R (bitEncode blocked, w) = false) ∧
    (∀ w, w.length ≤ p.eval 0 → R ([], w) = false) := by
  obtain ⟨p, R, hR, hs⟩ := calculationSolitaire_mem_NP
  refine ⟨p, R, hR, (hs _).mp solvable_yes, ?_, ?_⟩
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro h
    have he := (hs (bitEncode blocked)).mpr ⟨w, hw, h⟩
    rw [blocked_no] at he
    contradiction
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro h
    have he := (hs []).mpr ⟨w, hw, h⟩
    change false = true at he
    contradiction

end CSLibExtTest.Complexity.NPComplete.CalculationSolitaireCalculationSolitaireMemNP
