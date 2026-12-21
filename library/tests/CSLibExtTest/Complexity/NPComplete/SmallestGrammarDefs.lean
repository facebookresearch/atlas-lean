/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SmallestGrammarDefs
import CSLibExt.Computability.Languages.ContextFree.CYK

/-! # Tests for SMALLEST GRAMMAR instances and the size convention -/

namespace CSLibExtTest.Complexity.NPComplete.SmallestGrammarDefs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SmallestGrammar
open Cslib.Language

example (i : SmallestGrammarInstance) :
    smallestGrammarDec (bitEncode i) = true ↔ SmallestGrammarFeasible i := by
  simp [smallestGrammarDec]

-- An erasing rule costs nothing, not even a symbol for its left side.
example : SmallestGrammarFeasible ([], 0) := by
  refine ⟨⟨Unit, (), {⟨(), []⟩}⟩, ?_, by simp [grammarSize]⟩
  ext u
  rw [mem_language_iff_yields, yields_nonterminal_singleton_iff]
  simp only [Finset.mem_singleton, exists_eq_left, true_and]
  exact yields_nil_iff

-- A cyclic rule and an unreachable production both count toward the size.
example : grammarSize ⟨Bool, false, {⟨false, [.nonterminal false]⟩, ⟨false, []⟩,
    ⟨true, [.terminal 3, .terminal 5]⟩}⟩ = 3 := by decide

example : smallestGrammarDec [true] = false := by
  have h : bitDecode (α := SmallestGrammarInstance) [true] = none := rfl
  simp [smallestGrammarDec, h]

end CSLibExtTest.Complexity.NPComplete.SmallestGrammarDefs
