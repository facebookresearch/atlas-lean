/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.RationalSubsetMembership

/-! # Tests for rational subset membership -/

open Cslib.RationalSubsetMembership
open scoped Computability

private def onlyTrue : DFA Bool (Fin 3) where
  step q a := if q = 0 ∧ a = true then 1 else 2
  start := 0
  accept := {1}

private def sameLetter : FreeMonoid Bool →* FreeMonoid Unit :=
  FreeMonoid.lift fun _ => FreeMonoid.of ()

-- Distinct words can have the same evaluation, even without accepting the query word.
example : [false] ∉ onlyTrue.accepts ∧ YesInstance sameLetter onlyTrue [false] := by
  constructor
  · simp [DFA.mem_accepts, onlyTrue]
  · refine ⟨[true], ?_, by simp [sameLetter]⟩
    change onlyTrue.eval [true] ∈ onlyTrue.accept
    rw [DFA.eval_singleton]
    change (if (0 : Fin 3) = 0 ∧ true = true then 1 else 2) ∈ ({1} : Set (Fin 3))
    simp

private def rejectAll : DFA Bool Unit where
  step _ _ := ()
  start := ()
  accept := ∅

example (w : List Bool) : ¬ YesInstance sameLetter rejectAll w := by
  rintro ⟨z, hz, _⟩
  change rejectAll.eval z ∈ (∅ : Set Unit) at hz
  exact hz

example : IsRational sameLetter (image sameLetter onlyTrue.accepts) :=
  (isRational_iff_exists_dfa _ _).mpr ⟨Fin 3, inferInstance, onlyTrue, rfl⟩

private def block : Language Bool := {[false, true]}

-- An ordered concatenation in a noncommutative monoid gives an element of the closure.
example : FreeMonoid.ofList [false, true, false, true] ∈
    (↑(Submonoid.closure (image (MonoidHom.id (FreeMonoid Bool)) block)) :
      Set (FreeMonoid Bool)) := by
  rw [← image_kstar_eq_closure]
  refine ⟨[false, true, false, true], Language.mem_kstar.mpr
    ⟨[[false, true], [false, true]], rfl, ?_⟩, rfl⟩
  intro y hy
  have he : y = [false, true] := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using hy
  subst y
  change [false, true] ∈ ({[false, true]} : Set (List Bool))
  exact Set.mem_singleton _

example : (1 : FreeMonoid Bool) ∈ image (MonoidHom.id _) ((0 : Language Bool)∗) :=
  ⟨[], Language.nil_mem_kstar _, rfl⟩
