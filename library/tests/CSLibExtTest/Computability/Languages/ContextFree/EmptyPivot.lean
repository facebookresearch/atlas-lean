/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.EmptyPivot

/-! # Omitting the pivot independently, with and without intervening terminals -/

namespace CSLibExtTest.EmptyPivotCases

open EmptyPivot Cslib.Language

private abbrev G : ContextFreeGrammar Bool where
  NT := Bool
  initial := false
  rules := {⟨false,[.nonterminal true,.terminal false,.nonterminal true]⟩,
    ⟨false,[.nonterminal true,.nonterminal true]⟩,⟨true,[]⟩,
    ⟨true,[.nonterminal true,.nonterminal true]⟩,⟨true,[.terminal true]⟩}

private abbrev H := eliminate G true

-- Two separated pivot occurrences yield four choices; when adjacent, the two singleton
-- outcomes coincide. The pivot may not regenerate its own empty production via its self-rule.
example : (variants true [true,false,true]).card = 4 ∧ (variants true [true,true]).card = 3 ∧
    (⟨true,[]⟩ : ContextFreeRule Bool Bool) ∉ H.rules ∧
    (⟨false,[]⟩ : ContextFreeRule Bool Bool) ∈ H.rules := by decide

example : [] ∈ H.language ∧ [false] ∈ H.language := by
  constructor
  · exact mem_language_iff_yields.mpr (yields_of_rule (g := H) (r := ⟨false,[]⟩) (by decide) .nil)
  · exact mem_language_iff_yields.mpr (yields_of_rule (g := H) (r := ⟨false,[.terminal false]⟩)
      (by decide) (.terminal _ .nil))

example : H.language = G.language := (preserves G true (by decide)).2 (by decide)

-- In `false → true false true`, the two separated pivot occurrences give exactly four variants,
-- and the transformed grammar has both rules with exactly one occurrence omitted.
example : variants (.nonterminal true) [.nonterminal true, .terminal false, .nonterminal true] =
      ({[.nonterminal true, .terminal false, .nonterminal true],
        [.terminal false, .nonterminal true], [.nonterminal true, .terminal false],
        [.terminal false]} :
        Finset (List (Symbol Bool Bool))) ∧
    (⟨false,[.terminal false,.nonterminal true]⟩ : ContextFreeRule Bool Bool) ∈ H.rules ∧
    (⟨false,[.nonterminal true,.terminal false]⟩ : ContextFreeRule Bool Bool) ∈ H.rules := by
  decide

-- Both one-omitted words are derived directly in the transformed grammar, without `preserves`.
example : [true, false] ∈ H.language ∧ [false, true] ∈ H.language := by
  constructor
  · exact mem_language_iff_yields.mpr (yields_of_rule (g := H)
      (r := ⟨false,[.nonterminal true,.terminal false]⟩) (by decide)
      (Yields.nonterminal (g := H) (r := ⟨true,[.terminal true]⟩) (by decide) (.terminal _ .nil)
        (.terminal _ .nil)))
  · exact mem_language_iff_yields.mpr (yields_of_rule (g := H)
      (r := ⟨false,[.terminal false,.nonterminal true]⟩) (by decide)
      (.terminal _ (Yields.nonterminal (g := H) (r := ⟨true,[.terminal true]⟩) (by decide)
        (.terminal _ .nil) .nil)))

-- If the pivot itself is the start, its empty derivation can disappear entirely.
private abbrev onlyEmpty : ContextFreeGrammar Bool := ⟨Unit,(),{⟨(),[]⟩}⟩

example : [] ∈ onlyEmpty.language ∧ [] ∉ (eliminate onlyEmpty ()).language := by
  constructor
  · exact mem_language_iff_yields.mpr (yields_of_rule (g := onlyEmpty) (r := ⟨(),[]⟩)
      (by decide) .nil)
  · intro h
    have he : (eliminate onlyEmpty ()).rules = ∅ := by decide
    have hv : IsValuation (eliminate onlyEmpty ()) (fun _ => (0 : Language Bool)) := by
      intro r hr; rw [he] at hr; exact (Finset.notMem_empty _ hr).elim
    exact language_le_of_valuation hv h

end CSLibExtTest.EmptyPivotCases
