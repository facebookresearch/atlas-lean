/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.TypedBackgroundTheory

open TypedFirstOrder

namespace TypedBackgroundTheoryTest

private inductive Constant : List Bool → Bool → Type
  | value : Constant [] false

private inductive Predicate : List Bool → Type
  | accepts : Predicate [false]

private def signature : Signature Bool := ⟨Constant, Predicate⟩

private def carrier : Bool → Type
  | false => Bool
  | true => Unit

private def interpretation (b : Bool) : Interpretation signature where
  Carrier := carrier
  nonempty_carrier s := by
    cases s with
    | false => exact ⟨false⟩
    | true => exact ⟨()⟩
  function f _ := by cases f; exact b
  RelMap r inputs := by cases r; exact inputs 0 = true

private def theory (b : Bool) : BackgroundTheory signature where
  interpretations := {interpretation b}
  nonempty := ⟨interpretation b, rfl⟩

private abbrev NoVariables : Bool → Type := fun _ ↦ Empty

private def assignment (s : Bool) : Unit → carrier s :=
  match s with
  | false => fun _ ↦ false
  | true => fun _ ↦ ()

private def constant {Δ : List Bool} : Term signature NoVariables Δ false :=
  .app Constant.value (fun i ↦ Fin.elim0 i)

private def statement : Formula signature NoVariables [] :=
  .atom Predicate.accepts (fun i ↦ i.cases constant (fun j ↦ Fin.elim0 j))

-- The same sentence need not hold in different background theories.
example : (theory true).Valid statement := by
  intro M hM _
  have h : M = interpretation true := hM
  subst M
  rfl

example : ¬ (theory false).Valid statement := by
  intro h
  have hf : (false : Bool) = true :=
    h (interpretation false) rfl (fun _ x ↦ Empty.elim x)
  cases hf

-- A free variable is checked at every assignment, not just one.
private def openStatement : Formula signature (fun _ ↦ Unit) [] :=
  .equal (.free (s := false) ()) (.app Constant.value (fun i ↦ Fin.elim0 i))

example : ¬ (theory true).Valid openStatement := by
  intro h
  have hf : (false : Bool) = true := h (interpretation true) rfl assignment
  cases hf

-- A value equal to the constant exists, but the universally quantified formula fails.
example : ¬ (theory true).Valid (.all false (.equal (.bound .zero) constant)) := by
  intro h
  have hf : (false : Bool) = true :=
    h (interpretation true) rfl (fun _ x ↦ Empty.elim x) false
  cases hf

-- Comparing the inner and outer bound variables separates the two carriers.
private def allEqual (s : Bool) : Formula signature NoVariables [] :=
  .all s (.all s (.equal (.bound .zero) (.bound (.succ .zero))))

example : (theory false).Valid (allEqual true) := by
  intro M hM _
  have h : M = interpretation false := hM
  subst M
  intro a b
  exact @Subsingleton.elim Unit inferInstance b a

example : ¬ (theory false).Valid (allEqual false) := by
  intro h
  have hf : (false : Bool) = true :=
    h (interpretation false) rfl (fun _ x ↦ Empty.elim x) true false
  cases hf

-- Equalities to the constant in the inner scope still see the outer value.
example : ¬ (theory true).Valid
    (.all false (.all true (.equal (.bound (.succ .zero)) constant))) := by
  intro h
  have hf : (false : Bool) = true :=
    h (interpretation true) rfl (fun _ x ↦ Empty.elim x) false ()
  cases hf

private def falsum : Formula signature NoVariables [] := .falsum

example : ¬ (theory false).Valid falsum := by
  intro h
  exact h (interpretation false) rfl (fun _ x ↦ Empty.elim x)

example : (theory false).Valid (.implies falsum statement) := by
  intro _ _ _ h
  exact h.elim

example : ¬ (theory true).Valid (.implies statement falsum) := by
  intro h
  exact h (interpretation true) rfl (fun _ x ↦ Empty.elim x) rfl

end TypedBackgroundTheoryTest
