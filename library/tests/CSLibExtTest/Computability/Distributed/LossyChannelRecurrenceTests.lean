/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.LossyChannelRecurrence

/-!
# Tests for the recurrent state problem

* The bit string of an input with all four kinds of operation, field by field.
* `0`, incomplete bit strings, out-of-range indices, unknown tags and trailing bits are rejected.
* Repetitions at a deadlock count, and a control state that no computation visits is not
  recurrent.
* A control state is recurrent when a computation returns to it with ever different channel
  contents.
* The bound on the number of channels is "at most".
-/

@[expose] public section

namespace Cslib.Distributed.LossyChannelSystems.Tests

open RecurrentStateInstance

/-! ### The code -/

/-- Two control states and one action, channel and message, with one transition of each kind. -/
example : bits ⟨2, 1, 1, 1, 0, 1, [(0, .action none, 1), (1, .action (some 0), 0),
      (0, .send 0 0, 0), (1, .receive 0 0, 1)]⟩ =
    [true, true, false] ++ [true, false] ++ [true, false] ++ [true, false] ++
    [false] ++ [true, false] ++ [true, true, true, true, false] ++
    ([false] ++ [true, false] ++ [false]) ++
    ([true, false] ++ [false] ++ ([true, false] ++ [false])) ++
    ([false] ++ [false] ++ ([true, true, false] ++ [false] ++ [false])) ++
    ([true, false] ++ [true, false] ++ ([true, true, true, false] ++ [false] ++ [false])) := by
  decide

/-- One control state and nothing else, with bit string `10000000`. -/
example : code ⟨1, 0, 0, 0, 0, 0, []⟩ = 0b110000000 := by decide

example : decode 0b110000000 = some ⟨1, 0, 0, 0, 0, 0, []⟩ := by decide

/-- Zero has no leading one. -/
example : decode 0 = none := by decide

/-- The empty string and a string with a missing field. -/
example : decode 0b1 = none ∧ decode 0b11000000 = none := by decide

/-- A trailing bit. -/
example : decode 0b1100000000 = none ∧ decode 0b1100000001 = none := by decide

/-- One control state, but the initial one has number one. -/
example : ofBits ([true, false] ++ [false] ++ [false] ++ [false] ++ [true, false] ++ [false] ++
    [false]) = none := by decide

/-- One control state and one transition with the unknown tag four. -/
example : ofBits ([true, false] ++ [false] ++ [false] ++ [false] ++ [false] ++ [false] ++
    [true, false] ++ [false] ++ [false] ++ [true, true, true, true, false]) = none := by decide

/-! ### Recurrence -/

variable {S A C M : Type*} [Finite S] [Finite A] [Finite C] [Finite M] [DecidableEq C]

/-- With no transitions the initial global state is repeated forever, so exactly the initial
control state is recurrent. -/
theorem isRecurrentState_iff_of_transitions_eq_empty (L : LossyChannelSystem S A C M)
    (h : L.transitions = ∅) (s : S) : L.IsRecurrentState s ↔ s = L.initial := by
  have hstop (p : GlobalState S C M) (hp : p.2 = fun _ => []) : L.semantics.lts.IsTerminal p := by
    intro μ q hq
    rw [L.semantics.step_iff, h, hp] at hq
    simp at hq
  constructor
  · rintro ⟨γ, hγ, hs⟩
    rw [L.semantics.computation_iff, L.semantics.initial_eq] at hγ
    have hconst (n : ℕ) : γ n = (L.initial, fun _ => []) := by
      induction n with
      | zero => exact hγ.1
      | succ n ih =>
        rcases hγ.2 n with ⟨μ, hμ⟩ | ⟨-, hn⟩
        · exact absurd hμ (hstop _ (by rw [ih]) μ _)
        · rw [hn, ih]
    obtain ⟨n, hn⟩ := hs.nonempty
    rw [← show (γ n).1 = s from hn, hconst]
  · rintro rfl
    exact ⟨fun _ => (L.initial, fun _ => []), (L.semantics.computation_iff _).2
      ⟨L.semantics.initial_eq.symm, fun _ => .inr ⟨hstop _ rfl, rfl⟩⟩,
      by simp [Set.infinite_univ]⟩

/-- Repetitions at a deadlock count, and no channels are needed. -/
example : 0b110000000 ∈ recurrentStateProblem 0 := by
  rw [mem_recurrentStateProblem_iff_decode]
  refine ⟨⟨1, 0, 0, 0, 0, 0, []⟩, by decide, by simp, ?_⟩
  rw [isRecurrentState_iff_of_transitions_eq_empty _ rfl]
  rfl

/-- The designated control state is never visited. -/
example : code ⟨2, 0, 0, 0, 0, 1, []⟩ ∉ recurrentStateProblem ⊤ := by
  rw [code_mem_recurrentStateProblem_iff, isRecurrentState_iff_of_transitions_eq_empty _ rfl]
  exact fun h => absurd (show (1 : Fin 2) = 0 from h.2) (by decide)

/-- Zero codes no input. -/
example : 0 ∉ recurrentStateProblem ⊤ := by
  simp [mem_recurrentStateProblem_iff_decode, decode]

/-- With one channel, the answer is yes for the bounds from one on and no for the bound zero. -/
example (n : ℕ∞) : code ⟨1, 0, 1, 0, 0, 0, []⟩ ∈ recurrentStateProblem n ↔ 1 ≤ n := by
  rw [code_mem_recurrentStateProblem_iff, isRecurrentState_iff_of_transitions_eq_empty _ rfl]
  exact ⟨fun h => by simpa using h.1, fun h => ⟨by simpa using h, rfl⟩⟩

/-- A loop that sends a message forever returns to its control state with a longer channel word
every time. -/
example : code ⟨1, 0, 1, 1, 0, 0, [(0, .send 0 0, 0)]⟩ ∈ recurrentStateProblem 1 := by
  rw [code_mem_recurrentStateProblem_iff]
  refine ⟨by simp, fun n => (0, fun _ => List.replicate n 0),
    (Semantics.computation_iff _ _).2 ⟨rfl, fun n => .inl ⟨none,
      (Semantics.step_iff _ _ _ _).2 (.inl ⟨0, 0,
        List.mem_toFinset.2 (List.mem_singleton.2 rfl), rfl, funext fun c => ?_⟩)⟩⟩,
    by simp [Set.infinite_univ]⟩
  rw [Fin.eq_zero c]
  exact List.replicate_succ'

end Cslib.Distributed.LossyChannelSystems.Tests
