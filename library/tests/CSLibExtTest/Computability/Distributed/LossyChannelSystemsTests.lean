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

/-- The lossy channel system with initial control state `s₀` and transitions `δ`, with the
semantics its step and computation clauses describe. -/
def ofTransitions (s₀ : S) (δ : Finset (S × Operation A C M × S)) :
    LossyChannelSystem S A C M :=
  let lts : LTS (GlobalState S C M) (Option (Option A)) :=
    ⟨fun p label q =>
      (∃ (c : C) (m : M),
        (p.1, Operation.send c m, q.1) ∈ δ ∧ label = none ∧
        q.2 = Function.update p.2 c (p.2 c ++ [m])) ∨
      (∃ (c : C) (m : M) (w : C → List M),
        (p.1, Operation.receive c m, q.1) ∈ δ ∧ label = none ∧
        p.2 = Function.update w c (m :: w c) ∧ q.2 = w) ∨
      (∃ (c : C) (m : M) (x y : List M),
        label = none ∧ q.1 = p.1 ∧ p.2 c = x ++ m :: y ∧
        q.2 = Function.update p.2 c (x ++ y)) ∨
      (∃ a : Option A,
        (p.1, Operation.action a, q.1) ∈ δ ∧ label = some a ∧ q.2 = p.2)⟩
  { initial := s₀
    transitions := δ
    semantics :=
      { initial := (s₀, fun _ => [])
        initial_eq := rfl
        lts := lts
        step_iff := fun _ _ _ => Iff.rfl
        IsComputation := fun γ => γ 0 = (s₀, fun _ => []) ∧ ∀ n : ℕ,
          lts.UnlabelledTr (γ n) (γ (n + 1)) ∨ (lts.IsTerminal (γ n) ∧ γ (n + 1) = γ n)
        computation_iff := fun _ => Iff.rfl } }

example (s₀ : S) (δ : Finset (S × Operation A C M × S)) :
    (ofTransitions s₀ δ).initial = s₀ ∧ (ofTransitions s₀ δ).transitions = δ :=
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
