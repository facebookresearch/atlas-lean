/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.HistoryConstrainedSystem
import Mathlib.Tactic.FinCases

/-!
# Tests for history-constrained systems
-/

namespace Cslib.Automata.HistoryConstrainedSystem.Tests

/-- Toggle the state at every step. At `false` the history must be empty, and at `true`
it must consist of precisely one `true` letter. -/
private def toggle : HistoryConstrainedSystem Bool Bool where
  Tr q _ r := r = !q
  initial := false
  guard q _ _ _ := {w | w = if q then [true] else []}

example : [] ∈ toggle.language (finalStates {false}) :=
  ⟨fun _ => false, ⟨rfl, fun i => Fin.elim0 i⟩, rfl⟩

example : [true, false] ∈ toggle.language (finalStates {false}) := by
  refine ⟨fun i => decide (i.val = 1), ⟨rfl, ?_⟩, rfl⟩
  intro i
  fin_cases i <;> exact ⟨rfl, rfl⟩

-- The first letter, not the second, determines whether the second step is enabled.
example : [false, true] ∉ toggle.language (finalStates {false}) := by
  rintro ⟨s, ⟨h₀, steps⟩, _⟩
  obtain ⟨h₁, _⟩ := steps 0
  obtain ⟨_, hg⟩ := steps 1
  change s 0 = false at h₀
  change s 1 = !(s 0) at h₁
  change [false] = (if s 1 then [true] else []) at hg
  simp [h₁, h₀] at hg

-- Even guards that disable all transitions do not make the underlying LTS deterministic.
private def blocked : HistoryConstrainedSystem Bool Unit where
  Tr _ _ _ := True
  initial := false
  guard _ _ _ _ := 0

example : ¬ blocked.toLTS.Deterministic := by
  intro h
  exact Bool.false_ne_true (h.deterministic false () false true trivial trivial)

example : blocked.IsEmpty (finalStates {true}) := by
  ext w
  change (∃ s, blocked.IsAccepting (finalStates {true}) w s) ↔ False
  refine iff_false_intro ?_
  rintro ⟨s, ⟨h₀, steps⟩, ha⟩
  cases w with
  | nil => exact Bool.false_ne_true (h₀.symm.trans ha)
  | cons a w => exact (steps 0).choose_spec

-- A finite DFA can supply each transition's guard, independently of the final states of `A`.
example {Q α : Type*} [Finite α] [Finite Q] (A : HistoryConstrainedSystem Q α)
    (h : A.toLTS.Deterministic) (F : Set Q) (M : DFA α Bool)
    (hg : ∀ q a r t, A.guard q a r t = M.accepts) :
    A.InClass dfa Language.IsRegular (finalStates F) := by
  refine ⟨⟨⟨inferInstance, F, rfl⟩, h⟩, fun q a r t => ?_⟩
  exact ⟨Bool, inferInstance, M, (hg q a r t).symm⟩

-- Empty-stack acceptance and finite support both come from the existing PDA model.
example {α S Γ : Type} (M : PDA α S Γ) (h : M.FinitelySupported) :
    IsPushdownGuard M.accepts := ⟨S, Γ, M, h, rfl⟩

-- A net with one initial and final state and no transitions can test for the empty history.
example : IsReachOneDVASSGuard ({w | w = []} : Language Bool) := by
  let M : CounterNetsWanted.CounterNet Bool Unit 1 := ⟨{()}, {()}, ∅⟩
  refine ⟨Unit, inferInstance, M, ?_, ?_⟩
  · simp [CounterNetsWanted.CounterNet.IsDeterministic, M]
  ext w
  constructor
  · rintro rfl
    exact ⟨[((), 0)], ⟨.single _, ⟨(), 0, rfl, by simp [M], rfl⟩,
      ⟨(), 0, rfl, by simp [M]⟩⟩, (), rfl⟩
  · rintro ⟨cs, ⟨hrun, _⟩, _⟩
    cases hrun with
    | single => rfl
    | step h _ => simp [M] at h

end Cslib.Automata.HistoryConstrainedSystem.Tests
