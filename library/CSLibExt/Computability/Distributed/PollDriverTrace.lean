/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.OverwriteNewestRegister
public import CSLibExt.Foundations.Semantics.Peripheral.PollDriverSimulation

/-!
# A polling driver for the overwrite-newest register

The driver polls, reads and emits in separate atomic steps. The environment can publish at
any time, including between a poll and a read or between a read and an emit. Publications
are numbered consecutively from one. The driver starts idle with the register empty.

We use the peripheral protocol's labels: `deliver` is the driver's emit, and the only
`env` labels here are publications. There are no competing readers or separate retry steps.
-/

@[expose] public section

namespace Cslib.Distributed.PollDriverTrace

open Cslib.Distributed.OverwriteNewestRegister
open Cslib.Semantics.Peripheral.OverwriteSampleRegister
open Cslib.Semantics.Peripheral.SampleReadyProtocol
open Cslib.Semantics.Peripheral.PollDriverSimulation (StepLabel visibleLabel? visibleLabels)

/-- The driver is idle, has seen a nonempty slot, or holds a sample for emission. -/
inductive Driver (α : Type*) where
  | idle
  | polled
  | got (n : ℕ) (v : α)

/-- Atomic steps of the driver and publishing environment. The state records the driver,
publication count and register slot. A poll observes readiness without consuming the slot;
a read returns the current slot and clears it. Only a held sample can be emitted. -/
inductive Step {α : Type*} :
    Driver α × ℕ × Slot α → StepLabel α → Driver α × ℕ × Slot α → Prop where
  | publish (d : Driver α) (k : ℕ) (s : Slot α) (v : α) :
      Step (d, k, s) (.visible (.env (.publish (k + 1) v))) (d, k + 1, some (k + 1, v))
  | poll (k : ℕ) (s : Slot α) :
      Step (.idle, k, s) (.visible (.poll (ready s)))
        (if ready s then .polled else .idle, k, s)
  | readEmpty (k : ℕ) : Step (.polled, k, none) (.visible (.read none)) (.idle, k, none)
  | read (k n : ℕ) (v : α) :
      Step (.polled, k, some (n, v)) (.visible (.read (some (n, v)))) (.got n v, k, none)
  | emit (k n : ℕ) (v : α) (s : Slot α) :
      Step (.got n v, k, s) (.visible (.deliver n v)) (.idle, k, s)
  | internal (x : Driver α × ℕ × Slot α) : Step x .internal x

/-- The polling driver composed with the register and the publishing environment. -/
def system (α : Type*) : Cslib.LTS (Driver α × ℕ × Slot α) (StepLabel α) where
  Tr := Step

variable {α : Type*}

/-- Keep publications and reads, erasing polls, emissions and internal steps. -/
def event? (l : StepLabel α) : Option (Label α) :=
  (visibleLabel? l).bind registerLabel?

/-- The input operations of a register trace, without publication numbers or read results. -/
def inputs (events : List (Label α)) : List (Operation α) :=
  events.map fun
    | .publish _ v => .publish v
    | .read _ => .read

variable {x y : Driver α × ℕ × Slot α} {ls : List (StepLabel α)}

private theorem run_eq (h : (system α).MTr x ls y) :
    run.go x.2.1 x.2.2 (inputs (ls.filterMap event?)) = (ls.filterMap event?, y.2.2) := by
  induction h with
  | refl => rfl
  | stepL hs _ ih =>
    have prepend (l : Label α) := congrArg (fun p : List (Label α) × Slot α => (l :: p.1, p.2)) ih
    cases hs with
    | publish d k s v => exact prepend (.publish (k + 1) v)
    | read k n v => exact prepend (.read (some (n, v)))
    | readEmpty => exact prepend (.read none)
    | _ => exact ih

private def pending : Driver α → List ℕ
  | .got n _ => [n]
  | _ => []

private theorem emissions_eq (h : (system α).MTr x ls y) :
    deliveredIds (visibleLabels ls) ++ pending y.1 =
      pending x.1 ++ readIds (ls.filterMap event?) := by
  induction h with
  | refl => exact (List.append_nil _).symm
  | stepL hs _ ih =>
    cases hs with
    | poll k s => cases s <;> exact ih
    | emit k n v s => exact congrArg (n :: ·) ih
    | _ => exact ih

private theorem got_of_trace (h : (system α).MTr x ls y) {n : ℕ} {v : α}
    (hy : y.1 = .got n v) :
    (∃ pre gap, ls = pre ++ .visible (.read (some (n, v))) :: gap ∧
      deliveredIds (visibleLabels gap) = []) ∨
    (x.1 = .got n v ∧ deliveredIds (visibleLabels ls) = []) := by
  induction h with
  | refl => exact .inr ⟨hy, rfl⟩
  | @stepL _ l _ ls _ hs _ ih =>
    rcases ih hy with ⟨pre, gap, rfl, hgap⟩ | ⟨hgot, hgap⟩
    · exact .inl ⟨l :: pre, gap, rfl, hgap⟩
    · cases hs with
      | publish | internal => exact .inr ⟨hgot, hgap⟩
      | poll k s => cases s <;> cases hgot
      | read => cases hgot; exact .inl ⟨[], ls, rfl, hgap⟩
      | _ => cases hgot

/-- **A polling driver simulates the sampled-register specification.** Erasing the driver
matches each step with one register step or none. Every finite run from the idle driver,
zero publication count and empty slot projects to the register trace computed from its
publications and reads, with the same final slot. Emitted numbers strictly increase. Each
emit has a preceding successful read of the same pair with no intervening emit, and its
value is that of the indicated one-based publication.

Source: H. Kopetz, *Real-Time Systems: Design Principles for Distributed Embedded Applications*,
2nd edition, Springer, 2011, Chapter 4 (state messages with update-in-place semantics).

Source: N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapter 8 (automata,
traces and simulation relations). -/
theorem pollingDriver_correct :
    (∀ x l y, (system α).Tr x l y → (registerLTS α).MTr x.2.2 (event? l).toList y.2.2) ∧
    ∀ ls y, (system α).MTr (.idle, 0, none) ls y →
      let events := ls.filterMap event?
      let ops := inputs events
      run ops = (events, y.2.2) ∧ (registerLTS α).MTr none events y.2.2 ∧
      (deliveredIds (visibleLabels ls)).Pairwise (· < ·) ∧
      ∀ pre post n v, ls = pre ++ .visible (.deliver n v) :: post →
        (∃ before gap, pre = before ++ .visible (.read (some (n, v))) :: gap ∧
          deliveredIds (visibleLabels gap) = []) ∧
        0 < n ∧ (publications ops)[n - 1]? = some v := by
  constructor
  · intro x l y hs
    cases hs with
    | publish => exact .stepL (RegisterStep.publish _ _ _) .refl
    | read | readEmpty => exact .stepL (RegisterStep.read _) .refl
    | _ => exact .refl
  intro ls y h
  dsimp only
  have he : run (inputs (ls.filterMap event?)) = (ls.filterMap event?, y.2.2) := run_eq h
  have ht := run_valid (inputs (ls.filterMap event?))
  have hc := trace_correct (inputs (ls.filterMap event?))
  rw [he] at ht hc
  refine ⟨he, ht, ?_, ?_⟩
  · have hd : deliveredIds (visibleLabels ls) ++ pending y.1 = readIds (ls.filterMap event?) :=
      emissions_eq h
    exact hc.2.1.sublist (hd ▸ List.sublist_append_left _ _)
  · rintro pre post n v rfl
    obtain ⟨z, hz, hrest⟩ := h.split
    obtain ⟨_, hs, _⟩ := LTS.MTr.cons_iff.mp hrest
    have hgot : z.1 = .got n v := by cases hs; rfl
    obtain ⟨before, gap, rfl, hgap⟩ := (got_of_trace hz hgot).resolve_right (by simp)
    refine ⟨⟨before, gap, rfl, hgap⟩, hc.1 n v ?_⟩
    simp [List.filterMap_append, event?, visibleLabel?, registerLabel?]

end Cslib.Distributed.PollDriverTrace
