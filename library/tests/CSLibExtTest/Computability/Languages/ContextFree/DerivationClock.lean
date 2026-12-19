/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.DerivationClock

/-! # Exact clocks for a right-first derivation and the empty-word exception -/

open Cslib.Language

namespace CSLibExtTest.DerivationClock

private abbrev fork : ContextFreeRule Bool Bool := ⟨false, [.nonterminal true, .nonterminal true]⟩
private abbrev emit (a : Bool) : ContextFreeRule Bool Bool := ⟨true, [.terminal a]⟩
private abbrev erase : ContextFreeRule Bool Bool := ⟨false, []⟩
private abbrev G : ContextFreeGrammar Bool := ⟨Bool, false, {fork, emit false, emit true, erase}⟩

private theorem normal : IsChomskyNormalForm G := by
  constructor
  · intro r hr
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨true, true, rfl⟩
    · exact Or.inr (Or.inl ⟨false, rfl⟩)
    · exact Or.inr (Or.inl ⟨true, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · left
    intro r hr
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

-- The right child emits true before the left child emits false.
private theorem right_first : (productionLTS G).MTr [.nonterminal false]
    [fork, emit true, emit false] ([false, true].map Symbol.terminal) := by
  have h₁ : (productionLTS G).Tr [.nonterminal false] fork [.nonterminal true, .nonterminal true] :=
    ⟨by decide, ContextFreeRule.Rewrites.input_output⟩
  have h₂ : (productionLTS G).Tr [.nonterminal true, .nonterminal true] (emit true)
      [.nonterminal true, .terminal true] :=
    ⟨by decide, ContextFreeRule.Rewrites.cons _ ContextFreeRule.Rewrites.input_output⟩
  have h₃ : (productionLTS G).Tr [.nonterminal true, .terminal true] (emit false)
      [.terminal false, .terminal true] := ⟨by decide, ContextFreeRule.Rewrites.head _⟩
  exact .stepL h₁ (.stepL h₂ (.stepL h₃ .refl))

example : Relation.RelatesInSteps G.Produces [.nonterminal false]
    ([false, true].map Symbol.terminal) 3 := produces_in_steps_iff_trace.mpr ⟨_, right_first, rfl⟩

example (k : ℕ) (h : Relation.RelatesInSteps G.Produces [.nonterminal false]
    ([false, true].map Symbol.terminal) k) : k = 3 := by
  have he := (normal.derives_in_steps_iff (w := [false, true]) (by decide)).mp h
  change _ ∧ k + 1 = 4 at he
  omega

example (rs : List (ContextFreeRule Bool Bool))
    (h : (productionLTS G).MTr [.nonterminal false] rs ([false, true].map Symbol.terminal)) :
    rs.countP (fun r => r.output.length == 1) = 2 ∧
    rs.countP (fun r => r.output.length == 2) = 1 := by
  obtain ⟨ht, hb, -, -⟩ := normal.trace_counts (w := [false, true]) (by decide) h
  exact ⟨ht, Nat.succ.inj hb⟩

example (k : ℕ) : Relation.RelatesInSteps G.Produces [.nonterminal false] [] k ↔ k = 1 := by
  rw [normal.empty_in_steps_iff, and_iff_right (by decide)]

-- The no-epsilon alternative in the CNF definition allows the start symbol on a right-hand side.
private abbrev recur : ContextFreeGrammar Unit :=
  ⟨Unit, (), {⟨(), [.nonterminal (), .nonterminal ()]⟩, ⟨(), [.terminal ()]⟩}⟩

private theorem recur_normal : IsChomskyNormalForm recur := by
  constructor
  · intro r hr
    simp only [recur, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Or.inl ⟨(), (), rfl⟩
    · exact Or.inr (Or.inl ⟨(), rfl⟩)
  · right
    intro r hr
    simp only [recur, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> decide

example (k : ℕ) : ¬ Relation.RelatesInSteps recur.Produces [.nonterminal ()] [] k :=
  fun h => (by decide : (⟨(), []⟩ : ContextFreeRule Unit Unit) ∉ recur.rules)
    (recur_normal.empty_in_steps_iff.mp h).1

end CSLibExtTest.DerivationClock
