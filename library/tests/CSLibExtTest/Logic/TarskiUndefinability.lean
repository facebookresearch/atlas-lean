/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Logic.TarskiUndefinability

open FirstOrder FirstOrder.Language Cslib.Logic.FOL
open Cslib.Logic.ChurchWanted Arithmetic Cslib.Logic.TarskiWanted

-- A counterexample is a sentence code, not an arbitrary number outside the coding range.
example (τ : ArithmeticLanguage.BoundedFormula Empty 1) :
    ∃ σ : ArithmeticLanguage.Sentence,
      ¬ (τ.Realize Empty.elim (fun _ ↦ codeSentence σ) ↔ (ℕ ⊨ σ)) := by
  by_contra! h
  apply tarski_undefinability_of_truth τ
  intro σ
  rw [sentence_realize_iff (instantiate _ τ), realize_instantiate_formula, realize_numeral]
  exact h σ

-- The candidate x = 0 gives a false positive on the code of falsum.
example : let σ : ArithmeticLanguage.Sentence := ⊥
    let τ := eqF (bvar (0 : Fin 1)) zeroTermBound
    (ℕ ⊨ instantiate (numeral (codeSentence σ)) τ) ∧ ¬ (ℕ ⊨ σ) := by
  dsimp only
  constructor
  · rw [sentence_realize_iff, realize_instantiate_formula, realize_numeral]
    rfl
  · exact id
