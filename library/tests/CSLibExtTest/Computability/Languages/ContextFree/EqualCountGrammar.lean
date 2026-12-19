/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.EqualCountGrammar

open Cslib.Language

example : [] ∈ equalCountGrammar.language := by
  rw [equalCountGrammar_language]
  rfl

-- Both orders occur, and the numbers of bits agree even though this is not a Dyck word.
example : equalCountGrammar.Derives [.nonterminal equalCountGrammar.initial]
    ([true, false, false, true].map Symbol.terminal) := by
  rw [← ContextFreeGrammar.mem_language_iff, equalCountGrammar_language]
  rfl

example : [true, false, true] ∉ equalCountGrammar.language := by
  rw [equalCountGrammar_language]
  change [true, false, true].count false ≠ [true, false, true].count true
  decide
