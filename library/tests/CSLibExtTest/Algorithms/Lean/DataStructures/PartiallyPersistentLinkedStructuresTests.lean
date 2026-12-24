/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.PartiallyPersistentLinkedStructures

/-! # Two publications and an access to the older version -/

namespace Cslib.Algorithms.Lean.PartiallyPersistentLinkedStructures.Tests

private abbrev rep := partiallyPersistentRepresentation Nat 1 1 1
private abbrev empty := emptySnapshot Nat 1 1 1
private def node : Node Nat 1 1 := ⟨fun _ => 5, fun _ => none⟩

-- Allocate address 7 and install it as the sole entry in the same operation.
private def first : Snapshot Nat 1 1 1 :=
  ⟨Function.update empty.nodes 7 (some node), Function.update empty.entry 0 (some 7)⟩

private theorem allocate : Operation Nat 1 1 1 true empty ⟨first, {7}⟩ := by
  have create := Step.create (writable := true) ⟨empty, ∅⟩ 7 (fun _ => 5) rfl rfl
  exact (Relation.ReflTransGen.single create).tail
    (.writeEntry _ 0 (some 7) rfl (.inr ⟨7, rfl, Finset.mem_insert_self _ _⟩))

-- In a new operation the address has to be accessed again before changing its field.
private def second : Snapshot Nat 1 1 1 :=
  let changed := { node with information := Function.update node.information 0 9 }
  ⟨Function.update first.nodes 7 (some changed), Function.update first.entry 0 none⟩

private theorem changeAndUnlink : Operation Nat 1 1 1 true first ⟨second, {7}⟩ := by
  have visit := Step.entry (writable := true) ⟨first, ∅⟩ 0 7 node rfl rfl
  have change := (Relation.ReflTransGen.single visit).tail
    (.information _ 7 node 0 9 rfl (Finset.mem_insert_self _ _) rfl)
  exact change.tail (.writeEntry _ 0 none rfl (.inl rfl))

private def one : rep.State :=
  ⟨[first], .cons_cons ⟨_, allocate, rfl⟩ (.singleton _)⟩

private def two : rep.State :=
  ⟨[first, second], .cons_cons ⟨_, allocate, rfl⟩
    (.cons_cons ⟨_, changeAndUnlink, rfl⟩ (.singleton _))⟩

example : rep.update rep.initial 0 ⟨first, {7}⟩ one := ⟨rfl, ⟨_, rfl, allocate⟩, rfl⟩
example : rep.update one 1 ⟨second, {7}⟩ two := ⟨rfl, ⟨_, rfl, changeAndUnlink⟩, rfl⟩

-- The old entry still leads to the old node, even after the second update cleared it.
example : rep.access two 1 ⟨first, {7}⟩ two :=
  ⟨rfl, first, rfl, .single (.entry _ 0 7 node rfl rfl)⟩

example : rep.view two 2 = some second ∧ second.entry 0 = none ∧
    ((second.nodes 7).map fun n => n.information 0) = some 9 := ⟨rfl, rfl, rfl⟩

example (finish : OperationState Nat 1 1 1) (r : rep.State) : ¬ rep.update two 1 finish r :=
  fun h => (by decide : (1 : Nat) ≠ 2) ((rep.update_spec _ _ _ _).mp h).1

example (finish : OperationState Nat 1 1 1) (r : rep.State) : ¬ rep.access two 3 finish r := by
  rintro ⟨_, h, impossible, _⟩
  cases impossible

example : ¬ targetAllowed ∅ (some 7) := by simp [targetAllowed]

end Cslib.Algorithms.Lean.PartiallyPersistentLinkedStructures.Tests
