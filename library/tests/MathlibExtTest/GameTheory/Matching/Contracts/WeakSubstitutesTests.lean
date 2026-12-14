/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.Matching.Contracts.WeakSubstitutes

/-! # Tests for unilateral and bilateral substitutes

The two conditions differ from substitutes only in which menus they look at, so the tests pin
which menus each one covers: the witness that separates them, which of the two doctor
conditions each one imposes, and that a hospital choosing nothing satisfies all three.
-/

open Finset MathlibExt.GameTheory.Matching.Contracts

namespace MathlibExtTest.GameTheory.Matching.Contracts.WeakSubstitutesTests

/-! ### The hospital that prefers two specialists to one generalist -/

/-- Offered the generalist contract `0` and the specialist `3`, it takes the generalist. -/
private example : specialistPairChoice.choose {0, 3} = {0} := by decide

/-- Offered the second specialist as well, it drops the generalist and takes both specialists,
so the contract `3` it had rejected is now chosen. -/
private example : specialistPairChoice.choose {0, 1, 3} = {1, 3} := by decide

/-- That is the witness against unilateral substitutes: the doctor of the rejected contract
`3` names no contract of the menu `{0}`. -/
private example : exampleDoctor 3 ∉ ({0} : Finset (Fin 4)).image exampleDoctor := by decide

/-- Bilateral substitutes survives that witness because the doctor of the added contract `1`
does name a contract of `{0}`. -/
private example : exampleDoctor 1 ∈ ({0} : Finset (Fin 4)).image exampleDoctor := by decide

/-! ### What each condition rules out

Each of the next two tests fails if the condition is given the other one's doctor hypotheses. -/

private example : ¬ specialistPairChoice.UnilateralSubstitutes exampleDoctor :=
  not_unilateralSubstitutes_specialistPairChoice

private example : specialistPairChoice.BilateralSubstitutes exampleDoctor :=
  bilateralSubstitutes_specialistPairChoice

private example : ¬ crossSpecialtyChoice.Substitutes := not_substitutes_crossSpecialtyChoice

private example : crossSpecialtyChoice.UnilateralSubstitutes exampleDoctor :=
  unilateralSubstitutes_crossSpecialtyChoice

/-- The hospital of Example 3 inherits bilateral substitutes from unilateral substitutes, so
it separates substitutes from both conditions at once. -/
private example : crossSpecialtyChoice.BilateralSubstitutes exampleDoctor :=
  ChoiceFn.bilateralSubstitutes_of_unilateralSubstitutes unilateralSubstitutes_crossSpecialtyChoice

/-! ### Both hospitals are of the kind the source allows -/

/-- Example 1's hospital never holds two contracts of one doctor, so the separation it
witnesses is within the hospitals the source considers. -/
private example : specialistPairChoice.ChoosesFeasible exampleDoctor :=
  choosesFeasible_specialistPairChoice

/-- And Example 3's. -/
private example : crossSpecialtyChoice.ChoosesFeasible exampleDoctor :=
  choosesFeasible_crossSpecialtyChoice

/-- Holding at most one contract per doctor is a real restriction: a hospital that takes every
contract it is offered breaks it. -/
private def everythingChoice : ChoiceFn (Fin 4) where
  choose S := S
  choose_subset _ := Subset.refl _

private example : ¬ everythingChoice.ChoosesFeasible exampleDoctor := by
  unfold ChoiceFn.ChoosesFeasible; decide

/-! ### A degenerate hospital -/

/-- A hospital that chooses nothing. -/
private def nothingChoice : ChoiceFn (Fin 4) where
  choose _ := ∅
  choose_subset _ := empty_subset _

private example : nothingChoice.Substitutes := fun _ _ _ => by simp [nothingChoice]

private example : nothingChoice.UnilateralSubstitutes exampleDoctor :=
  ChoiceFn.unilateralSubstitutes_of_substitutes _ fun _ _ _ => by simp [nothingChoice]

private example : nothingChoice.ChoosesFeasible exampleDoctor := by
  unfold ChoiceFn.ChoosesFeasible; decide

/-- The conditions take the doctor map as a parameter, so they say something for every way of
assigning doctors to contracts. -/
private example (d : Fin 4 → Fin 2) : nothingChoice.UnilateralSubstitutes d :=
  fun _ _ _ _ _ => by simp [nothingChoice]

end MathlibExtTest.GameTheory.Matching.Contracts.WeakSubstitutesTests
