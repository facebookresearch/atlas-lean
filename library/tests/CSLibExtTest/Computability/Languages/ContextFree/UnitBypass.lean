/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.UnitBypass

/-! # A cycle, a target self-loop, a copied empty exit and an exit outside the cycle -/

namespace CSLibExtTest.UnitBypass

open _root_.UnitBypass Cslib.Language

private abbrev G : ContextFreeGrammar Bool where
  NT := Bool
  initial := false
  rules := {⟨false,[.nonterminal true]⟩,⟨true,[.nonterminal false]⟩,
    ⟨true,[.nonterminal true]⟩,⟨true,[]⟩,⟨true,[.terminal true]⟩}

private abbrev H := bypass G false true

-- The target's self-loop must not resurrect the bypassed edge. Its edge back to the source
-- does create a *different* unit rule, so this single bypass is not global unit removal.
example : (⟨false,[.nonterminal true]⟩ : ContextFreeRule Bool Bool) ∉ H.rules ∧
    (⟨false,[.nonterminal false]⟩ : ContextFreeRule Bool Bool) ∈ H.rules ∧
    (⟨false,[]⟩ : ContextFreeRule Bool Bool) ∈ H.rules := by decide

example : [true] ∈ H.language := by
  apply mem_language_iff_yields.mpr
  exact yields_of_rule (g := H) (r := ⟨false,[.terminal true]⟩) (by decide) (.terminal _ .nil)

example : (bypass G true true).language = G.language := (preserves G true true (by decide)).2

example (w : List Bool) : H.Derives [.terminal false,.nonterminal false] (w.map .terminal) ↔
    G.Derives [.terminal false,.nonterminal false] (w.map .terminal) :=
  (preserves G false true (by decide)).1 _ _

end CSLibExtTest.UnitBypass
