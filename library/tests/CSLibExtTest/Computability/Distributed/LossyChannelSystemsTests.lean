/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.LossyChannelSystems

/-!
# Tests for lossy channel systems

* Every choice of finite control states, actions, channels and messages, an initial control
  state and a finite set of transitions gives a lossy channel system: the structure is not
  vacuous.
* A message can be lost from any position of a channel, without a label.
* With no transitions, the initial global state has no successor, so the constant sequence is a
  computation.
-/

@[expose] public section

namespace Cslib.Distributed.LossyChannelSystems.Tests

variable {S A C M : Type*} [Finite S] [Finite A] [Finite C] [Finite M] [DecidableEq C]

example (s₀ : S) (δ : Finset (S × Operation A C M × S)) :
    (LossyChannelSystem.ofTransitions s₀ δ).initial = s₀ ∧
      (LossyChannelSystem.ofTransitions s₀ δ).transitions = δ :=
  ⟨rfl, rfl⟩

/-- A message can be lost from any position of a channel, by a step without a label. -/
example (L : LossyChannelSystem S A C M) (s : S) (w : C → List M) (c : C) (x y : List M)
    (m : M) (h : w c = x ++ m :: y) :
    L.semantics.lts.Tr (s, w) none (s, Function.update w c (x ++ y)) :=
  (L.semantics.step_iff _ _ _).2 (Or.inr (Or.inr (Or.inl ⟨c, m, x, y, rfl, rfl, h, rfl⟩)))

/-- With no transitions, the initial global state has no successor, so the constant sequence at
it is a computation. -/
example (L : LossyChannelSystem S A C M) (h : L.transitions = ∅) :
    L.semantics.IsComputation fun _ => L.semantics.initial := by
  rw [L.semantics.computation_iff]
  refine ⟨rfl, fun _ => Or.inr ⟨fun μ q hq => ?_, rfl⟩⟩
  rw [L.semantics.step_iff, L.semantics.initial_eq, h] at hq
  simp at hq

end Cslib.Distributed.LossyChannelSystems.Tests
