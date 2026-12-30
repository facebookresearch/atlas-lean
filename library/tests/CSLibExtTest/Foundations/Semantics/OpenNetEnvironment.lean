/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.OpenNetEnvironment

/-! An ordinary relay with two ports, and a net with no interface. -/

set_option autoImplicit false

open Cslib PlaceTransitionNet

namespace OpenNetEnvironmentTests

private def relay : OpenPlaceTransitionNet Bool Unit where
  net := {
    nonempty := ⟨.inr ()⟩
    initial := fun _ ↦ 0
    input := fun p _ ↦ if p then 0 else 1
    output := fun _ p ↦ if p then 1 else 0 }
  ordinary := by
    rintro (p | t) (q | u) h <;> try exact (Nat.lt_irrefl 0 h).elim
    · cases p <;> first | rfl | exact (Nat.lt_irrefl 0 h).elim
    · cases q <;> first | rfl | exact (Nat.lt_irrefl 0 h).elim
  kind p := if p then .output else .input
  finals := {fun _ ↦ 0}
  noIncoming := by intro p; cases p <;> simp
  noOutgoing := by intro p; cases p <;> simp
  initial_zero _ _ := rfl
  final_zero := by rintro m (rfl : m = _) _ _; rfl
  paired := ⟨fun _ ↦ ⟨true, rfl⟩, fun _ ↦ ⟨false, rfl⟩⟩

private def i : relay.Port := ⟨false, by decide⟩
private def o : relay.Port := ⟨true, by decide⟩

example : relay.rename false = .inr i ∧ relay.rename true = .inr o := ⟨rfl, rfl⟩

example : i ∈ relay.env.inputs ∧ o ∈ relay.env.outputs := ⟨rfl, rfl⟩

example : relay.env.label (.inl ()) = none ∧
    relay.env.label (.inr i) = some i ∧ relay.env.label (.inr o) = some o := ⟨rfl, rfl, rfl⟩

example : relay.env.net.output (.inr i) (.inr i) = 1 ∧
    relay.env.net.input (.inr o) (.inr o) = 1 := by
  simp [OpenPlaceTransitionNet.env, relay, i, o]

example : relay.env.net.input (.inr i) (.inl ()) = 1 ∧
    relay.env.net.output (.inl ()) (.inr o) = 1 := ⟨rfl, rfl⟩

example : relay.env.net.initial ∈ relay.env.finals := ⟨relay.net.initial, rfl, rfl⟩

private def closedNet : OpenPlaceTransitionNet Unit Empty where
  net := {
    nonempty := ⟨.inl ()⟩
    initial := fun _ ↦ 3
    input := fun _ t ↦ t.elim
    output := fun t ↦ t.elim }
  ordinary := by
    rintro (p | t) (q | u) h <;> first | cases t | cases u | exact (Nat.lt_irrefl 0 h).elim
  kind _ := .internal
  finals := ∅
  noIncoming := by simp
  noOutgoing := by simp
  initial_zero := by simp
  final_zero := by simp
  paired := by simp

example : closedNet.env.net.initial (closedNet.rename ()) = 3 := rfl

example : IsEmpty closedNet.Transition := by
  constructor
  rintro (t | ⟨p, h⟩)
  · exact t.elim
  · exact h rfl

end OpenNetEnvironmentTests
