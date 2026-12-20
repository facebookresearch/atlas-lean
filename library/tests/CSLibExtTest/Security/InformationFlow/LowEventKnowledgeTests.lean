/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.InformationFlow.LowEventKnowledge

namespace Cslib.Security.InformationFlow.LowEventKnowledge.Tests

private def policy (x : Nat) : Bool := x != 0
private def start : Memory := fun _ => 0
private def program : Command := .declassify 0 (.literal (-1))
private def finish : Memory := Function.update start 0 (-1)
private def event : LowEvent policy := .write (lowProjection policy finish)

-- A low declassification emits the updated projection, without a release tag.
private theorem observeWrite : Emits policy (.running start program) [event]
    (.running finish .skip) :=
  Relation.ReflTransGen.single ⟨some event, .command (.declassify start 0 (.literal (-1))), rfl⟩

private theorem complete : Emits policy (.running start program) [event, .terminate]
    (.terminated finish) :=
  Relation.ReflTransGen.tail observeWrite ⟨some .terminate, .terminate finish, rfl⟩

example : [event] ∈ (attackerKnowledge policy).prefixLanguage program start :=
  ⟨[event, .terminate], ⟨start, finish, LowEquiv.refl .., complete⟩, [.terminate], rfl⟩

-- The same input explains both the running prefix and the terminated trace.
example : start ∈ (attackerKnowledge policy).terminationInsensitive program start [event] :=
  ⟨⟨LowEquiv.refl .., Or.inl ⟨finish, .skip, observeWrite⟩⟩,
    ⟨LowEquiv.refl .., finish, _, complete⟩⟩

example : start ∈ (attackerKnowledge policy).raw program start [event, .terminate] :=
  ⟨LowEquiv.refl .., Or.inr ⟨finish, complete⟩⟩

-- An empty observation still rules out an input with a different public value.
example : finish ∉ (attackerKnowledge policy).raw program start [] := by
  intro h
  exact (by decide : (-1 : Int) ≠ 0) (lowEquiv_iff.mp h.1 0 (by decide))

example (Γ : Nat → Bool) (c : Command) (low₀ : Memory) :
    (attackerKnowledge Γ).terminationInsensitive c low₀ [] =
      (attackerKnowledge Γ).initial c low₀ :=
  (attackerKnowledge Γ).empty_eq c low₀

end Cslib.Security.InformationFlow.LowEventKnowledge.Tests
