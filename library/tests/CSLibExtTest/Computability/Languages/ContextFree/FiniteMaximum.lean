/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.FiniteMaximum
import Mathlib.Data.Set.Finite.Basic

/-! # Maximum-length and single-nonterminal grammar tests -/

open Cslib.Language

namespace CSLibExtTest.FiniteMaximum

-- A sufficiently long member forces infinitude, even if the grammar also has short words.
example {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT] (hg : IsChomskyNormalForm g)
    (hN : Fintype.card g.NT = 3) {w : List T} (hw : w ∈ g.language) (hl : 5 ≤ w.length) :
    Set.Infinite g.language := by
  intro hfin
  have hb := hg.length_le_of_finite hfin hw
  rw [hN] at hb
  change w.length ≤ 4 at hb
  omega

-- N = 1, over an infinite alphabet. This CNF accepts both epsilon and a one-letter word.
private abbrev tiny : ContextFreeGrammar ℕ := ⟨Unit, (), {⟨(), []⟩, ⟨(), [.terminal 7]⟩}⟩

private theorem normal : IsChomskyNormalForm tiny := by
  constructor
  · intro r hr
    simp only [tiny, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨7, rfl⟩)
  · left
    intro r hr
    simp only [tiny, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> decide

example : [] ∈ tiny.language ∧ [7] ∈ tiny.language := by
  constructor
  · exact mem_language_iff_yields.mpr
      (yields_of_rule (g := tiny) (r := ⟨(), []⟩) (by decide) .nil)
  · exact mem_language_iff_yields.mpr
      (yields_of_rule (g := tiny) (r := ⟨(), [.terminal 7]⟩) (by decide) (.terminal _ .nil))

example (w : List ℕ) (hw : w ∈ tiny.language) : w.length ≤ 1 := by
  have hsub : tiny.language ≤ ({[], [7]} : Language ℕ) := by
    apply language_le_of_valuation (g := tiny) (V := fun _ => {[], [7]})
    intro r hr v hv
    simp only [tiny, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Or.inl hv
    · change v ∈ ({[7]} : Language ℕ) * 1 at hv
      rw [mul_one] at hv
      exact Or.inr hv
  have hfin : Set.Finite ({[], [7]} : Set (List ℕ)) := (Set.finite_singleton _).insert _
  exact normal.length_le_of_finite (hfin.subset hsub) hw

-- Rules for the empty language: sole nonterminal, no productions.
example : ∃ g : ContextFreeGrammar Bool, (∀ A : g.NT, A = g.initial) ∧ g.rules = ∅ := by
  obtain ⟨g, hone, -, hrules⟩ := exists_single_nonterminal_grammar_of_finite
    (L := (0 : Language Bool)) Set.finite_empty
  exact ⟨g, hone, Finset.eq_empty_iff_forall_notMem.mpr fun r hr => by
    obtain ⟨w, hw, -⟩ := (hrules r).mp hr
    exact hw⟩

-- Part (2) allows a single rule to emit a long word without auxiliary nonterminals.
example (w : List Bool) : ∃ g : ContextFreeGrammar Bool, (∀ A : g.NT, A = g.initial) ∧
    g.Produces [.nonterminal g.initial] (w.map .terminal) := by
  obtain ⟨g, hone, -, hrules⟩ := exists_single_nonterminal_grammar_of_finite
    (L := ({w} : Language Bool)) (Set.finite_singleton w)
  exact ⟨g, hone, ⟨g.initial, w.map .terminal⟩, (hrules _).mpr ⟨w, rfl, rfl⟩,
    ContextFreeRule.Rewrites.input_output⟩

end CSLibExtTest.FiniteMaximum
