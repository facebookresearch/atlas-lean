/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.StringConstraints.SemenovArithmetic

open Cslib.AutomatedReasoning.StringConstraints.Semenov

example : value ([] : List (Letter 2)) = fun _ => 0 := rfl

example : value [![true, false], ![false, true]] = ![2, 1] := by
  funext i
  fin_cases i <;> decide

example (L : Language (Letter 2)) : pad (pad L) = pad L := (zeroClosed_pad L).symm

example (L : Language (Letter 2)) : values (pad (pad L)) = values L := by
  rw [values_pad, values_pad]

-- Both arguments select the same variable. The empty word witnesses the zero tuple.
private def zeros : RegularPredicate 2 := ⟨by decide, 1, Cslib.Language.IsRegular.one⟩

example (v : Fin 1 → ℕ) : v ∈ (Formula.reg zeros (fun _ => 0)).satisfying ↔ v 0 = 0 := by
  change v ∘ _ ∈ values (pad zeros.language) ↔ _
  rw [values_pad]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain rfl : w = [] := hw
    exact (congrFun h 0).symm
  · intro h
    exact ⟨[], rfl, funext fun _ => h.symm⟩

example (P : RegularPredicate 0) : False := Nat.lt_irrefl 0 P.pos

-- The same formula cannot serve as the argument to negation.
example : Formula.ex (.reg zeros (fun _ => 0)) ∈ theory := by
  fail_if_success let _ : Formula true 0 := .neg (.ex (.reg zeros (fun _ => 0)))
  refine ⟨0, ?_⟩
  change _ ∈ values (pad zeros.language)
  rw [values_pad]
  exact ⟨[], rfl, rfl⟩

example {k n : ℕ} (P : RegularPredicate k) (x : Fin k → Fin n) :
    0 < (Formula.reg P x).size ∧
      IsLeast {m : ℕ | ∃ M : DFA (Letter k) (Fin m), M.accepts = pad P.language}
        (Formula.reg P x).size := ⟨P.states_pos, P.isLeast_states⟩

-- The indices in the body stand for the inner witness and the outer exponent, respectively.
example : Formula.all (.ex (.atom (.power 0 1))) ∈ ordinaryTheory := by
  intro y
  exact ⟨2 ^ y, rfl⟩

example : (Formula.ex (.conj (.reg zeros (fun _ => 0))
    (.neg (.disj (.atom (.power 0 0)) (.atom (.power 0 0))))) : Formula true 0).IsExistential := by
  simp [Formula.IsExistential, Formula.IsQuantifierFree]

example : ¬(Formula.ex (.all (.atom (.power 0 1))) : Formula true 0).IsExistential := by
  simp [Formula.IsExistential, Formula.IsQuantifierFree]

example : ¬(Formula.conj (.ex (.atom (.power 0 0)))
    (.reg zeros (fun _ => 0)) : Formula true 1).IsExistential := by
  simp [Formula.IsExistential, Formula.IsQuantifierFree]

-- Written in binary as -10x+1x=-11, with the same x in both summands.
private def linear : Equation 1 := .linear 2 ![-2, 1] (fun _ => 0) (-3)

example : linear.Holds ![3] := by
  unfold linear Equation.Holds
  decide

example : linear.symbols = 11 := by decide

example : (Formula.ex (.conj (.atom linear) (.neg (.atom (.power 0 0)))) : Formula true 0).size =
    11 + 6 := by rfl
