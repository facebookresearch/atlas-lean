/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Security.TOSecurity
import Mathlib.Basic.Finite.Prod

/-!
# Tests for TO-security

A writer toggles a bit. A relay copies it to a second bit, which the reader sees. We vary
whether the relay itself observes the bit it copies.
-/

namespace Cslib.Security.StateObservedMachine.Tests

inductive Role
  | writer
  | relay
  | reader
  deriving DecidableEq

open Role

instance instFintypeRole : Fintype Role where
  elems := {writer, relay, reader}
  complete u := by cases u <;> simp

def path : NoninterferencePolicy Role where
  allows u v := u = v ∨ (u = writer ∧ v = relay) ∨ (u = relay ∧ v = reader)
  refl _ := Or.inl rfl

example : path.allows writer relay ∧ path.allows relay reader ∧ ¬path.allows writer reader := by
  simp [path]

def link (visible : Bool) : StateObservedMachine (Bool × Bool) Role Bool Role where
  start := (false, false)
  tr s
    | writer => (!s.1, s.2)
    | relay => (s.1, s.1)
    | reader => s
  dom := id
  obs s
    | writer => s.1
    | relay => visible && s.1
    | reader => s.2

example (visible : Bool) : (link visible).IsFiniteState := by
  rw [isFiniteState_iff]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

-- Finite states, actions and domains are not enough if the observation type is infinite.
example (M : StateObservedMachine Bool Role ℕ Role) : ¬M.IsFiniteState := by
  intro h
  exact (M.isFiniteState_iff.mp h).2.2.2.false

example (x : Bool) : absorptiveConcat [] x = [x] := by simp [absorptiveConcat]

example : absorptiveConcat [true, true, false] false = [true, true, false] := by
  simp [absorptiveConcat]

-- A change at the very last step is already in the view, even for a non-actor.
example : (link true).view relay ([] ++ [writer]) = [.inr false, .inr true] := by
  rw [view_append_singleton]
  simp [link, FLTS.mtr, absorptiveConcat]

-- The reader's idle step disappears, but the relay's own action separates equal observations.
example : (link true).view relay [writer, reader, relay] =
    [.inr false, .inr true, .inl relay, .inr true] := by
  simp [view, view.step, link, absorptiveConcat]

-- Only the relay can send to the reader here. It sends its view *before* the copy.
example : (link true).transmitted path reader (([] ++ [writer]) ++ [relay]) =
    .send (.initial false) [.inr false, .inr true] relay := by
  simp only [transmitted_append_singleton, transmitted_nil, view_append_singleton, view_nil]
  simp [path, link, FLTS.mtr, absorptiveConcat]

-- Reflexive transmissions retain the previous record, not just the latest view.
example : (link true).transmitted path writer (([] ++ [writer]) ++ [writer]) =
    .send (.send (.initial false) [.inr false] writer) [.inr false, .inl writer, .inr true]
      writer := by
  simp only [transmitted_append_singleton, transmitted_nil, view_append_singleton, view_nil]
  simp [path, link, FLTS.mtr, absorptiveConcat]

-- When the relay is blind, copying leaks a change that its view did not record.
example : ¬(link false).TOSecure path := by
  intro secure
  have h : (link false).transmitted path reader (([] ++ [writer]) ++ [relay]) =
      (link false).transmitted path reader ([] ++ [relay]) := by
    simp only [transmitted_append_singleton, transmitted_nil, view_append_singleton, view_nil]
    simp [path, link, FLTS.mtr, absorptiveConcat]
  have heq := secure reader _ _ h
  simp [link, FLTS.mtr] at heq

-- If no observation depends on the state, every pair of runs agrees at each domain.
example (p : NoninterferencePolicy Role) (f : Role → Bool) :
    TOSecure { link false with obs := fun _ => f } p := by
  intro u α β _
  rfl

end Cslib.Security.StateObservedMachine.Tests
