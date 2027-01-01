/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Compression.GrammarAndMacroMeasures
public import Mathlib.Tactic.FinCases

/-!
# Tests: grammar size and bidirectional macro scheme size

A two-rule program for `0 0`, an invalid program whose first rule refers to its own nonterminal,
and macro schemes for the empty string, a one-letter string and `0 0`, the last with a copy
pointing to the right, and a self-copying phrase that is no macro scheme.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.GrammarAndMacroMeasuresTests

open Cslib.Algorithms.Lean.Compression

/-- The program `X₀ → 0`, `X₁ → X₀ X₀` with start `X₁`. -/
def twoZeros : SLP ℕ := ⟨[.letter 0, .pair 0 0], 1⟩

example : twoZeros.generated = [0, 0] := by decide

example : twoZeros.IsSLPFor [0, 0] := by decide

example : smallestSLPSize [0, 0] ≤ 2 :=
  Nat.sInf_le ⟨twoZeros, ⟨by decide, by decide⟩, rfl⟩

/-- A rule using a nonterminal that is not earlier makes the program invalid. -/
example : ¬ (⟨[.pair 0 0], 0⟩ : SLP ℕ).IsValid := by decide

example : macroSchemeSize ([] : List ℕ) = 0 :=
  Nat.le_zero.mp <| Nat.sInf_le ⟨[], ⟨rfl, fun k => k.elim0, fun _ h => absurd h (by simp)⟩, rfl⟩

example : macroSchemeSize [7] ≤ 1 := by
  refine Nat.sInf_le ⟨[⟨1, none⟩], ⟨rfl, ?_, ?_⟩, rfl⟩
  · intro k
    fin_cases k
    simp
  · intro p hp
    have hp0 : p = 0 := by simpa using hp
    subst hp0
    exact ⟨0, Relation.ReflTransGen.refl, ⟨0, rfl, rfl⟩⟩

/-- For `0 0`, the first position copies the second one, an explicit letter to its right. -/
example : macroSchemeSize [0, 0] ≤ 2 := by
  refine Nat.sInf_le ⟨[⟨1, some 1⟩, ⟨1, none⟩], ⟨rfl, ?_, ?_⟩, rfl⟩
  · intro k
    fin_cases k <;> simp [MacroPhrase.start]
  · intro p hp
    have hp' : p = 0 ∨ p = 1 := by simp at hp; omega
    rcases hp' with rfl | rfl
    · refine ⟨1, Relation.ReflTransGen.single ⟨0, 1, rfl, ?_, ?_, ?_⟩, ⟨1, rfl, rfl⟩⟩ <;>
        simp [MacroPhrase.start]
    · exact ⟨1, Relation.ReflTransGen.refl, ⟨1, rfl, rfl⟩⟩

/-- A phrase copying itself never reaches an explicit letter, so it is no macro scheme. -/
example : ¬ IsBidirectionalMacroScheme [0] [⟨1, some 0⟩] := by
  rintro ⟨-, -, h⟩
  obtain ⟨_, -, k, hk, -⟩ := h 0 (by simp)
  fin_cases k
  simp at hk

end Cslib.Algorithms.Lean.GrammarAndMacroMeasuresTests
