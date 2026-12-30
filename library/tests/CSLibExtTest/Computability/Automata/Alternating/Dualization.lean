/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Automata.Alternating.Dualization

/-! # Tests for complementing alternating automata by dualization -/

namespace Cslib.Automata

open PositiveFormula

-- Dualizing exchanges the connectives and the constants and keeps the variables.
example : (PositiveFormula.and (.var 0) (.or (.var 1) (.const true)) : PositiveFormula (Fin 2)).dual
    = .or (.var 0) (.and (.var 1) (.const false)) := rfl
example : (PositiveFormula.var 1 : PositiveFormula (Fin 2)).dual = .var 1 := rfl

-- Dualizing twice gives the formula back.
example (f : PositiveFormula (Fin 3)) : f.dual.dual = f := by
  induction f with
  | var q => rfl
  | const b => cases b <;> rfl
  | and f g ihf ihg => simp only [dual, ihf, ihg]
  | or f g ihf ihg => simp only [dual, ihf, ihg]

-- A word is accepted by the dual automaton exactly when the automaton rejects it.
example (A : AlternatingFinite (Fin 2) Bool) (w : List Bool) :
    w ∈ ({ start := A.start, final := A.finalᶜ, step := fun q a => (A.step q a).dual } :
      AlternatingFinite (Fin 2) Bool).language ↔ w ∉ A.language := by
  rw [AlternatingFinite.language_dual]
  exact Iff.rfl

end Cslib.Automata
