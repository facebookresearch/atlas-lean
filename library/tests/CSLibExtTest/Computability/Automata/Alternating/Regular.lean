/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Automata.Alternating.Regular

/-! # Tests for alternating automata on finite words and the regular languages -/

namespace Cslib.Automata.AlternatingFinite

-- The level automaton starts from the level of the root alone and accepts on levels of final
-- states.
example (A : AlternatingFinite (Fin 2) Bool) : A.levels.start = {{A.start}} := rfl
example (A : AlternatingFinite (Fin 2) Bool) (T : Set (Fin 2)) :
    T ∈ A.levels.accept ↔ T ⊆ A.final := Iff.rfl

-- The language of an alternating automaton is regular, and so is its complement.
example {S : Type} [Fintype S] (A : AlternatingFinite S Bool) : A.language.IsRegular :=
  (nfa_alternating_regular.{0, 0, 0}.2.2 _).mpr ⟨S, inferInstance, A, rfl⟩
example {S : Type} [Fintype S] (A : AlternatingFinite S Bool) : A.languageᶜ.IsRegular :=
  ((nfa_alternating_regular.{0, 0, 0}.2.2 _).mpr ⟨S, inferInstance, A, rfl⟩).compl

-- A regular language is the language of an alternating automaton.
example (L : Language Bool) (h : L.IsRegular) :
    ∃ (S : Type) (_ : Fintype S) (A : AlternatingFinite S Bool), A.language = L :=
  (nfa_alternating_regular.{0, 0, 0}.2.2 L).mp h

end Cslib.Automata.AlternatingFinite
