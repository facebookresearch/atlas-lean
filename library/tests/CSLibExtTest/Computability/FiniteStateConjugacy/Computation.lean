/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.FiniteStateConjugacy.Computation

open Cslib.Turing Cslib.FiniteStateConjugacy Relation

private def stop : SingleTapeTM Unit where
  State := Unit
  q₀ := ()
  tr _ a := (⟨a, none⟩, none)

-- The transition into the halting state is forbidden even on the empty input.
example : ¬∃ v, Legal (Machine.rule stop) v ∧ Spells v (Machine.marked stop []) := by
  rw [Machine.plane_iff, not_not]
  exact ⟨_, ReflTransGen.single (stop.step_some stop.q₀ (BiTape.mk₁ [])), rfl⟩

private def stay : SingleTapeTM Unit where
  State := Unit
  q₀ := ()
  tr q a := (⟨a, none⟩, some q)

-- A machine keeping its state, head and symbol has a legal infinite tableau.
example (w : List Unit) : ∃ v, Legal (Machine.rule stay) v ∧ Spells v (Machine.marked stay w) := by
  rw [Machine.plane_iff]
  rintro ⟨c, hc, he⟩
  have h : c.state ≠ none := by
    clear he
    induction hc with
    | refl => simp [SingleTapeTM.initCfg]
    | @tail c c' _ hs ih =>
      obtain ⟨_ | q, t⟩ := c
      · exact (ih rfl).elim
      rw [SingleTapeTM.TransitionRelation, SingleTapeTM.step_some] at hs
      obtain rfl := Option.some.inj hs
      exact Option.some_ne_none _
  exact h he
