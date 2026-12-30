/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.EDT0LCopySystemNotIsContextFree
import CSLibExt.Computability.Languages.ContextFree.BinaryNonsquares

/-!
# Tests: the binary copy language is not context-free
-/

namespace CSLibExtTest.TheoryOfComputation.EDT0LCopySystemNotIsContextFree

open Cslib.Language Cslib.Language.EDT0L

private theorem copySystem_language :
    copySystem.language = {u : List Bool | ∃ v, u = v ++ v} := by
  ext u
  exact mem_copySystem_language_iff u

-- The words `vv`, described without the copy system, do not form a context-free language.
private theorem copies_not_isContextFree :
    ¬ Language.IsContextFree {u : List Bool | ∃ v, u = v ++ v} :=
  copySystem_language ▸ copySystem_not_isContextFree

-- Some EDT0L language is not context-free.
example : ∃ L : Language Bool, IsEDT0L L ∧ ¬ L.IsContextFree :=
  ⟨_, isEDT0L_copy, copies_not_isContextFree⟩

-- The binary words that are not of the form `vv` form a context-free language whose complement
-- is not context-free.
example : ∃ L : Language Bool, L.IsContextFree ∧ ¬ (Lᶜ).IsContextFree := by
  refine ⟨copySystem.languageᶜ, copySystem_language ▸ binaryNonsquares_isContextFree, ?_⟩
  rw [compl_compl]
  exact copySystem_not_isContextFree

-- Every grammar misses some word `vv` or generates some word of another form.
example (g : ContextFreeGrammar Bool) :
    (∃ v : List Bool, v ++ v ∉ g.language) ∨ ∃ u ∈ g.language, ∀ v, u ≠ v ++ v := by
  by_contra! h
  refine copies_not_isContextFree ⟨g, ?_⟩
  ext u
  constructor
  · exact h.2 u
  · rintro ⟨v, rfl⟩
    exact h.1 v

private def nonemptyCopies : Language Bool := {u | ∃ v : List Bool, v ≠ [] ∧ u = v ++ v}

private theorem copySystem_language_eq_add_one :
    copySystem.language = nonemptyCopies + 1 := by
  ext u
  rw [mem_copySystem_language_iff, Language.mem_add, Language.mem_one]
  constructor
  · rintro ⟨v, rfl⟩
    by_cases hv : v = []
    · exact .inr (by rw [hv, List.append_nil])
    · exact .inl ⟨v, hv, rfl⟩
  · rintro (⟨v, -, rfl⟩ | rfl)
    · exact ⟨v, rfl⟩
    · exact ⟨[], rfl⟩

-- The empty word plays no special role: the words `vv` with `v` nonempty do not form a
-- context-free language either.
example : ¬ nonemptyCopies.IsContextFree := by
  intro h
  apply copySystem_not_isContextFree
  rw [copySystem_language_eq_add_one]
  exact IsContextFree.add h IsContextFree.one

end CSLibExtTest.TheoryOfComputation.EDT0LCopySystemNotIsContextFree
