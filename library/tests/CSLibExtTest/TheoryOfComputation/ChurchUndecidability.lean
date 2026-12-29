/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.ChurchUndecidability

/-!
# Tests for first-order validity of arithmetic sentences
-/

namespace Cslib.Logic.ChurchWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

private def validCode (n : ℕ) : Prop :=
  ∃ φ : ArithmeticLanguage.Sentence,
    codeSentence φ = n ∧ ∀ (M : Type) [ArithmeticLanguage.Structure M], M ⊨ φ

-- The complement, which includes both false sentences and malformed codes, is also undecidable.
example : ¬ ComputablePred (fun n : ℕ => ¬ validCode n) := by
  intro h
  exact church_fol_validity_undecidable (h.not.of_eq fun _ => not_not)

-- A universal reflexive equality gives a positive instance over every structure.
example : validCode (codeSentence
    ((Arithmetic.eqF (Arithmetic.bvar (0 : Fin 1)) (Arithmetic.bvar 0)).all)) := by
  refine ⟨_, rfl, ?_⟩
  intro M inst
  apply BoundedFormula.realize_all.mpr
  intro x
  rfl

-- The zero code is well formed, but its sentence is false in the standard structure.
example : ¬ validCode 0 := by
  rintro ⟨φ, hφ, hvalid⟩
  change codeFormula φ = 0 at hφ
  have hzero (tag payload : ℕ) (h : 0 < tag) : Nat.pair tag payload ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le h (Nat.left_le_pair _ _))
  cases φ with
  | falsum => exact hvalid ℕ
  | rel R _ => exact R.elim
  | equal _ _ => exact hzero 1 _ (by decide) hφ
  | imp _ _ => exact hzero 2 _ (by decide) hφ
  | all _ => exact hzero 3 _ (by decide) hφ

-- Tag 4 cannot encode a sentence, regardless of its payload.
example : ¬ validCode (Nat.pair 4 0) := by
  rintro ⟨φ, hφ, _⟩
  change codeFormula φ = Nat.pair 4 0 at hφ
  cases φ with
  | falsum => exact (by decide : (0 : ℕ) ≠ Nat.pair 4 0) hφ
  | rel R _ => exact R.elim
  | equal _ _ => exact (by decide : (1 : ℕ) ≠ 4) (Nat.pair_eq_pair.mp hφ).1
  | imp _ _ => exact (by decide : (2 : ℕ) ≠ 4) (Nat.pair_eq_pair.mp hφ).1
  | all _ => exact (by decide : (3 : ℕ) ≠ 4) (Nat.pair_eq_pair.mp hφ).1

end Cslib.Logic.ChurchWanted
