/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.CnfPrefix

/-! # Tests of partial, terminal-consuming, and endmarker transitions -/

open Cslib.Language Cslib.Language.CnfPrefix Relation

private abbrev G : ContextFreeGrammar Bool :=
  ⟨Bool, false, {⟨false,[.nonterminal true,.nonterminal true]⟩, ⟨true,[.terminal false]⟩}⟩
private theorem normal : IsChomskyNormalForm G := by
  constructor
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Or.inl ⟨true,true,rfl⟩
    · obtain rfl := Finset.mem_singleton.mp hr; exact Or.inr (.inl ⟨false,rfl⟩)
  · right; intro r hr; rcases Finset.mem_insert.mp hr with rfl | h
    · decide
    · cases Finset.mem_singleton.mp h; decide

-- One expansion followed by a fused terminal read leaves the second variable pending.
example : RelatesInSteps (Guarded G) ((parser G).initConfig [false,true]) ⟨(),[true],[true]⟩ 2 := by
  apply (interior_iff G normal [false] [true] (by decide) [true] (Or.inl (by decide)) 2).mp
  have first := LeftStep.rule (g := G) (r := ⟨false,[.nonterminal true,.nonterminal true]⟩)
    (by decide) [] []
  have second := LeftStep.rule (g := G) (r := ⟨true,[.terminal false]⟩) (by decide) []
    [.nonterminal true]
  exact (RelatesInSteps.single first).tail _ _ _ _ second

-- At EOF the leftmost grammar can still expand; the printed lookahead table cannot.
example : LeftStep G [.nonterminal false] [.nonterminal true,.nonterminal true] ∧
    ¬Guarded G ⟨(),[],[false]⟩ ⟨(),[],[true,true]⟩ := by
  refine ⟨LeftStep.rule (g := G) (r := ⟨false,[.nonterminal true,.nonterminal true]⟩) (by decide) [] [], ?_⟩
  intro h; exact h.2.1 (by decide) rfl

-- An empty start production really does accept when the input head is at the endmarker.
private abbrev nullable : ContextFreeGrammar Bool := ⟨Unit, (), {⟨(), []⟩}⟩
example : ∃ n, RelatesInSteps (Guarded nullable) ((parser nullable).initConfig [])
    ⟨(), [], []⟩ n := by
  have cnf : IsChomskyNormalForm nullable := by
    constructor
    · intro r hr; cases Finset.mem_singleton.mp hr; exact Or.inr (.inr ⟨rfl, rfl⟩)
    · left; intro r hr; cases Finset.mem_singleton.mp hr; simp
  apply (guarded_accepts nullable cnf []).mp
  apply mem_language_iff_yields.mpr
  exact yields_of_rule (g := nullable) (r := ⟨(), []⟩) (by decide) Yields.nil
