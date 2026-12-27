/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.PrivateRuleChain

/-! # Long alternatives with a shared literal suffix and genuinely private helpers -/

namespace CSLibExtTest.PrivateChainCases

open PrivateRuleChain Cslib.Language

private abbrev rhs := List (Symbol Bool Unit)
private abbrev suffix : rhs := [.terminal true,.terminal false,.terminal true]
private abbrev a : ContextFreeRule Bool Unit := ⟨(),.terminal false :: suffix⟩
private abbrev b : ContextFreeRule Bool Unit := ⟨(),.terminal true :: suffix⟩
private abbrev G : ContextFreeGrammar Bool := ⟨Unit,(),{a,b,⟨(),[]⟩}⟩
private abbrev H := compile G

-- Each four-letter alternative contributes three distinct productions; their shared suffix
-- does not merge the two private chains. The empty rule is the seventh production.
example : H.rules.card = 7 ∧ (chain a (.inl ()) a.output).length = 3 ∧
    (chain b (.inl ()) b.output).length = 3 := by decide

-- A private suffix cannot escape from a's chain to b's pending pair.
example : (⟨.inr (a,suffix),[.terminal true,.nonterminal (.inr (b,[.terminal false,.terminal true]))]⟩ :
    ContextFreeRule Bool H.NT) ∉ H.rules := by decide

example : Relation.RelatesInSteps H.Produces [.nonterminal (.inl ())]
    [.terminal false,.terminal true,.terminal false,.terminal true] 3 :=
  (expansion G).2 a (by decide)

example : [] ∈ H.language ∧ H.language = G.language :=
  ⟨ContextFreeGrammar.Produces.single ⟨⟨.inl (),[]⟩,by decide,ContextFreeRule.Rewrites.input_output⟩,
    language_eq G⟩

end CSLibExtTest.PrivateChainCases
