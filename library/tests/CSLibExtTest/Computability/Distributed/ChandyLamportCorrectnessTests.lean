/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.ChandyLamportCorrectness

/-!
# Tests for the correctness of the Chandy–Lamport snapshot algorithm

Example 2.2 and Section 4 of Chandy and Lamport, with two processes `p = false` and `q = true`
and two channels: the channel `false` from `p` to `q` and the channel `true` from `q` to `p`.
States and messages are natural numbers: `p` moves between `A = 0` and `B = 1`, `q` between
`C = 0` and `D = 1`, and the messages are `M = 0` and `M' = 1`. The system's events are the three
events of the computation of the example.

* The events `p sends M`, `q sends M'`, `p receives M'` form a computation with global states
  `S₀, S₁, S₂, S₃`.
* The algorithm runs as in Section 4: `p` records `A` in `S₀` and sends its marker; after the
  three events, `q` receives the marker, records `D` and sends its marker; `p` has received `M'`
  in between, which it records for the channel from `q`, and then receives the marker.
* The recorded global state, with `p` in `A`, `q` in `D`, an empty channel from `p` to `q` and
  `M'` in transit from `q` to `p`, is none of `S₀, S₁, S₂, S₃`.
* The run satisfies the hypotheses of `snapshot_correct` with `ι = 0` and `φ = 3`, the numbers of
  events before the algorithm is initiated and before it terminates.
* With a delayed marker, `p` records `A` at once but sends its marker only after `q` has sent
  `M'`, and cannot send `M` before its marker; that run records the same global state and also
  satisfies the hypotheses of `snapshot_correct`.
-/

@[expose] public section

namespace Cslib.Distributed.ChandyLamport.CorrectnessTests

/-- `p` sends `M` along the channel to `q`, moving from `A` to `B`. -/
def e₀ : Event Bool Bool ℕ ℕ := ⟨false, 0, 1, .send false 0⟩

/-- `q` sends `M'` along the channel to `p`, moving from `C` to `D`. -/
def e₁ : Event Bool Bool ℕ ℕ := ⟨true, 0, 1, .send true 1⟩

/-- `p` receives `M'` along the channel from `q`, moving from `B` back to `A`. -/
def e₂ : Event Bool Bool ℕ ℕ := ⟨false, 1, 0, .recv true 1⟩

/-- The system of Example 2.2, with the three events of its computation. The channel `c` leads
from the process `c` to the other process. -/
def sys : System Bool Bool ℕ ℕ where
  src := id
  tgt := not
  init := fun _ => 0
  events := {e₀, e₁, e₂}
  src_eq_of_send e he c m h := by
    rcases he with rfl | rfl | rfl <;> cases h <;> rfl
  tgt_eq_of_recv e he c m h := by
    rcases he with rfl | rfl | rfl <;> cases h
    rfl

/-- The global state after the first event. -/
def S₁ : GlobalState Bool Bool ℕ ℕ := sys.initial.next e₀

/-- The global state after the second event. -/
def S₂ : GlobalState Bool Bool ℕ ℕ := S₁.next e₁

/-- The global state after the third event. -/
def S₃ : GlobalState Bool Bool ℕ ℕ := S₂.next e₂

theorem isComputation : sys.IsComputation [e₀, e₁, e₂] S₃ [sys.initial, S₁, S₂, S₃] :=
  .stepL ⟨by simp [sys], ⟨rfl, (fun _ _ h => by cases h)⟩, rfl⟩ <|
  .stepL ⟨by simp [sys], ⟨rfl, (fun _ _ h => by cases h)⟩, rfl⟩ <|
  .stepL ⟨by simp [sys], ⟨rfl, (fun _ _ h => by cases h; rfl)⟩, rfl⟩ <|
  .refl S₃

/-- `p` records `A`. -/
def A₁ : SnapshotState Bool Bool ℕ ℕ := sys.snapshotInitial.recordAt false

/-- `p` sends its marker. -/
def A₂ : SnapshotState Bool Bool ℕ ℕ := A₁.addMarker false

/-- `p` sends `M`. -/
def A₃ : SnapshotState Bool Bool ℕ ℕ := A₂.applyEvent e₀

/-- `q` sends `M'`. -/
def A₄ : SnapshotState Bool Bool ℕ ℕ := A₃.applyEvent e₁

/-- `p` receives `M'` and records it for the channel from `q`. -/
def A₅ : SnapshotState Bool Bool ℕ ℕ := A₄.applyEvent e₂

/-- `q` receives the marker from `p` and records `D`. -/
def A₆ : SnapshotState Bool Bool ℕ ℕ := (A₅.recordAt true).removeMarker false

/-- `q` sends its marker. -/
def A₇ : SnapshotState Bool Bool ℕ ℕ := A₆.addMarker true

/-- `p` receives the marker from `q`. -/
def A₈ : SnapshotState Bool Bool ℕ ℕ := A₇.removeMarker true

/-- The steps of the run. -/
def steps : List (SnapshotStep Bool Bool ℕ ℕ) :=
  [.record false, .sendMarker false, .event e₀, .event e₁, .event e₂, .receiveMarker false,
    .sendMarker true, .receiveMarker true]

theorem steps_execution : sys.snapshotLTS.Execution sys.snapshotInitial steps A₈
    [sys.snapshotInitial, A₁, A₂, A₃, A₄, A₅, A₆, A₇, A₈] :=
  .stepL ⟨rfl, rfl⟩ <|
  .stepL ⟨rfl, rfl, rfl⟩ <|
  .stepL ⟨by simp [sys], rfl, (fun _ _ h => by cases h), (fun _ _ h _ => by cases h; rfl),
    rfl⟩ <|
  .stepL ⟨by simp [sys], rfl, (fun _ _ h => by cases h), (fun _ _ _ hr => absurd hr (by decide)),
    rfl⟩ <|
  .stepL ⟨by simp [sys], rfl, (fun _ _ h => by cases h; rfl), (fun _ _ h => by cases h), rfl⟩ <|
  .stepL ⟨rfl, rfl⟩ <|
  .stepL ⟨rfl, rfl, rfl⟩ <|
  .stepL ⟨rfl, rfl⟩ <|
  .refl A₈

theorem terminated : A₈.Terminated :=
  ⟨fun p => by cases p <;> rfl, fun c => by cases c <;> rfl⟩

theorem events_steps : steps.filterMap SnapshotStep.event? = [e₀, e₁, e₂] := rfl

/-- The recorded global state: `p` in `A`, `q` in `D`, the channel from `p` to `q` empty and
`M'` in transit from `q` to `p`. -/
theorem recordedState_eq : A₈.recordedState.state false = 0 ∧ A₈.recordedState.state true = 1 ∧
    A₈.recordedState.chan false = [] ∧ A₈.recordedState.chan true = [1] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The recorded global state is none of the global states of the computation. -/
example : A₈.recordedState ∉ [sys.initial, S₁, S₂, S₃] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg (fun S : GlobalState Bool Bool ℕ ℕ => S.state true) h) (by decide)
  · exact absurd (congrArg (fun S : GlobalState Bool Bool ℕ ℕ => S.state false) h) (by decide)
  · exact absurd (congrArg (fun S : GlobalState Bool Bool ℕ ℕ => S.state false) h) (by decide)
  · exact absurd (congrArg (fun S : GlobalState Bool Bool ℕ ℕ => S.chan false) h) (by decide)

/-- The run satisfies the hypotheses of `snapshot_correct`, with `ι = 0` and `φ = 3`. -/
example := snapshot_correct sys steps_execution terminated (ι := 0) (φ := 3) (by decide)
  (by rw [events_steps]; rfl)
  (fun σ₁ s σ₂ h _ => ⟨Nat.zero_le _, by
    have := ((List.prefix_append σ₁ (s :: σ₂)).filterMap SnapshotStep.event?).length_le
    rwa [← h, events_steps] at this⟩)

/-! A delayed marker: `p` records `A` at once but sends its marker only after `q` has sent `M'`,
and `p` cannot send `M` before its marker. -/

/-- After recording, `p` cannot send `M` before its marker. -/
example (X : SnapshotState Bool Bool ℕ ℕ) : ¬ sys.snapshotLTS.Tr A₁ (.event e₀) X :=
  fun ⟨_, _, _, hsend, _⟩ => absurd (hsend false 0 rfl rfl) (by decide)

/-- `q` sends `M'`, after `p` records. -/
def B₂ : SnapshotState Bool Bool ℕ ℕ := A₁.applyEvent e₁

/-- `p` sends its marker. -/
def B₃ : SnapshotState Bool Bool ℕ ℕ := B₂.addMarker false

/-- `p` sends `M`, behind its marker. -/
def B₄ : SnapshotState Bool Bool ℕ ℕ := B₃.applyEvent e₀

/-- `q` receives the marker from `p` and records `D`. -/
def B₅ : SnapshotState Bool Bool ℕ ℕ := (B₄.recordAt true).removeMarker false

/-- `q` sends its marker. -/
def B₆ : SnapshotState Bool Bool ℕ ℕ := B₅.addMarker true

/-- `p` receives `M'` and records it for the channel from `q`. -/
def B₇ : SnapshotState Bool Bool ℕ ℕ := B₆.applyEvent e₂

/-- `p` receives the marker from `q`. -/
def B₈ : SnapshotState Bool Bool ℕ ℕ := B₇.removeMarker true

/-- The steps of the run with a delayed marker. -/
def delayedSteps : List (SnapshotStep Bool Bool ℕ ℕ) :=
  [.record false, .event e₁, .sendMarker false, .event e₀, .receiveMarker false,
    .sendMarker true, .event e₂, .receiveMarker true]

theorem delayedSteps_execution : sys.snapshotLTS.Execution sys.snapshotInitial delayedSteps B₈
    [sys.snapshotInitial, A₁, B₂, B₃, B₄, B₅, B₆, B₇, B₈] :=
  .stepL ⟨rfl, rfl⟩ <|
  .stepL ⟨by simp [sys], rfl, (fun _ _ h => by cases h), (fun _ _ _ hr => absurd hr (by decide)),
    rfl⟩ <|
  .stepL ⟨rfl, rfl, rfl⟩ <|
  .stepL ⟨by simp [sys], rfl, (fun _ _ h => by cases h), (fun _ _ h _ => by cases h; rfl),
    rfl⟩ <|
  .stepL ⟨rfl, rfl⟩ <|
  .stepL ⟨rfl, rfl, rfl⟩ <|
  .stepL ⟨by simp [sys], rfl, (fun _ _ h => by cases h; rfl), (fun _ _ h => by cases h), rfl⟩ <|
  .stepL ⟨rfl, rfl⟩ <|
  .refl B₈

/-- The run with a delayed marker records the same global state as the run of Section 4. -/
theorem delayed_recordedState : B₈.Terminated ∧ B₈.recordedState = A₈.recordedState :=
  ⟨⟨fun p => by cases p <;> rfl, fun c => by cases c <;> rfl⟩,
    GlobalState.ext (funext fun p => by cases p <;> rfl) (funext fun c => by cases c <;> rfl)⟩

/-- The run with a delayed marker satisfies the hypotheses of `snapshot_correct`, with `ι = 0`
and `φ = 3`. -/
example := snapshot_correct sys delayedSteps_execution delayed_recordedState.1 (ι := 0) (φ := 3)
  (by decide) (by rfl)
  (fun σ₁ s σ₂ h _ => ⟨Nat.zero_le _, by
    have := ((List.prefix_append σ₁ (s :: σ₂)).filterMap SnapshotStep.event?).length_le
    rwa [← h] at this⟩)

end Cslib.Distributed.ChandyLamport.CorrectnessTests
