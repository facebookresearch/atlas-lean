/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Earley
public import CSLibExt.Computability.Languages.ContextFree.Reduced
public import CSLibExt.Computability.Languages.ContextFree.Useful

@[expose] public section

/-!
# Tests for useful nonterminals

* In `S → a | B`, where `B` has no production, `S` is useful and `B` is not, so not every
  nonterminal that the grammar mentions is useful.
* In `S → a`, every nonterminal that the grammar mentions is useful, although its type of
  nonterminals is `ℕ`.
-/

set_option autoImplicit false

open Cslib.Language

namespace CSLibExtTest.Computability.Languages.ContextFree.Useful

/-- `S → a | B`, with `S, B = 0, 1` and no production for `B`. -/
abbrev g : ContextFreeGrammar Bool where
  NT := ℕ
  initial := 0
  rules := {⟨0, [.terminal true]⟩, ⟨0, [.nonterminal 1]⟩}

/-- `S` is useful: `S ⇒ a`. -/
theorem isUseful_initial : IsUseful g 0 :=
  ⟨[], [], [true], ContextFreeGrammar.Derives.refl _,
    ContextFreeGrammar.Produces.single
      ⟨⟨0, [.terminal true]⟩, by decide, ContextFreeRule.Rewrites.input_output⟩⟩

/-- `B` derives no word of terminals, so it is not useful. -/
theorem not_isUseful_one : ¬ IsUseful g 1 := by
  intro h
  obtain ⟨y, hy⟩ := h.exists_derives
  obtain ⟨r, hr, hin, -⟩ := exists_rule_of_yields_singleton (yields_of_derives hy)
  simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> simp at hin

/-- `B` is mentioned by `g`, so not every nonterminal that `g` mentions is useful. -/
example : ¬ ∀ A ∈ grammarNTs g, IsUseful g A := fun h ↦
  not_isUseful_one (h 1 (mem_grammarNTs_of_mem_output (r := ⟨0, [.nonterminal 1]⟩)
    (by decide) (by simp)))

/-- `S → a`, with `S = 0`, over the type of nonterminals `ℕ`. -/
abbrev g₁ : ContextFreeGrammar Bool where
  NT := ℕ
  initial := 0
  rules := {⟨0, [.terminal true]⟩}

/-- Every nonterminal that `S → a` mentions is useful: the hypothesis constrains only the
nonterminals the grammar mentions, not the whole type `ℕ`. -/
example : ∀ A ∈ grammarNTs g₁, IsUseful g₁ A := by
  intro A hA
  simp only [grammarNTs, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton,
    exists_eq_left, mem_formNTs, List.mem_singleton, reduceCtorEq, or_false, or_self] at hA
  subst hA
  exact ⟨[], [], [true], ContextFreeGrammar.Derives.refl _,
    ContextFreeGrammar.Produces.single
      ⟨⟨0, [.terminal true]⟩, by decide, ContextFreeRule.Rewrites.input_output⟩⟩

end CSLibExtTest.Computability.Languages.ContextFree.Useful
