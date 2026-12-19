/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.PetersonElectionMessageComplexity
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for Peterson's ring election

The ring of three processes with initial values `1, 3, 2` of the Chang–Roberts tests, run along
the schedule `0, 1, 2, 0, 1, 2, 0, 1`.

* After three deliveries every process has sent the larger of its value and the first value it
  received, and waits for the second value of phase `1`.
* After six, processes `0` and `1` are relays, and process `2`, whose first value `3` is at least
  its value `2` and its second value `3`, has started phase `2` with temporary value `3`.
* After eight, process `0` has relayed `3` to process `1`, which received its own initial value
  and is elected, and no delivery is possible. One of the three processes has started phase `2`.
* The theorem applies to this execution: process `1` has the largest initial value, and the `8`
  deliveries and `8` messages sent are within the bound `2 · 3 · ⌊log₂ 3⌋ + 3 = 9`.
* On a ring of one process, the initial message elects it, and the bound `1` is attained.
-/

@[expose] public section

namespace Cslib.Distributed.PetersonElection.MessageComplexityTests

/-- A schedule that `List.foldlM` runs from `s` to `t` is a multistep transition from `s` to
`t`. -/
theorem mtr_of_foldlM {n : ℕ} {v : Fin (n + 1) → ℕ} :
    ∀ {s t : State n} {ks : List (Fin (n + 1))},
      ks.foldlM (deliver v) s = some t → (lts v).MTr s ks t
  | s, t, [], h => by
      obtain rfl : s = t := by simpa using h
      exact .refl
  | s, t, k :: ks, h => by
      cases hd : deliver v s k with
      | none => simp [hd] at h
      | some u => exact .stepL hd (mtr_of_foldlM (by simpa [hd] using h))

/-- The initial values. -/
def vals : Fin 3 → ℕ := ![1, 3, 2]

/-- The election run. -/
def schedule : List (Fin 3) := [0, 1, 2, 0, 1, 2, 0, 1]

example : ((schedule.take 3).foldlM (deliver vals) (initial vals)).map
    (fun s => (s.mode 0, s.mode 1, s.mode 2)) =
    some (.waitSecond 1 2, .waitSecond 3 1, .waitSecond 2 3) := by
  decide

example : ((schedule.take 3).foldlM (deliver vals) (initial vals)).map
    (fun s => (s.chan 0, s.chan 1, s.chan 2, s.sent)) = some ([3], [2], [3], 6) := by
  decide

example : ((schedule.take 6).foldlM (deliver vals) (initial vals)).map
    (fun s => (s.mode 0, s.mode 1, s.mode 2)) = some (.relay, .relay, .waitFirst 3) := by
  decide

example : ((schedule.take 6).foldlM (deliver vals) (initial vals)).map
    (fun s => (s.phase 0, s.phase 1, s.phase 2, s.sent)) = some (1, 1, 2, 7) := by
  decide

example : (schedule.foldlM (deliver vals) (initial vals)).map
    (fun s => (s.mode 0, s.mode 1, s.mode 2)) = some (.relay, .elected, .waitFirst 3) := by
  decide

example : (schedule.foldlM (deliver vals) (initial vals)).map
    (fun s => (s.chan 0, s.chan 1, s.chan 2, s.phase 0, s.phase 1, s.phase 2)) =
    some ([], [], [], 1, 1, 2) := by
  decide

/-- The election run ends with process `1` elected, no delivery possible, and `8` messages
sent. -/
theorem run_schedule : ∃ t, (lts vals).MTr (initial vals) schedule t ∧ t.mode 1 = .elected ∧
    (∀ k, deliver vals t k = none) ∧ t.sent = 8 := by
  cases h : schedule.foldlM (deliver vals) (initial vals) with
  | none =>
      have : (schedule.foldlM (deliver vals) (initial vals)).isSome = true := by decide
      rw [h] at this
      exact absurd this (by decide)
  | some t =>
      have hstate : (schedule.foldlM (deliver vals) (initial vals)).map
          (fun s => (s.mode 1, (deliver vals s 0).isNone, (deliver vals s 1).isNone,
            (deliver vals s 2).isNone, s.sent)) = some (.elected, true, true, true, 8) := by
        decide
      rw [h] at hstate
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq,
        Option.isNone_iff_eq_none] at hstate
      obtain ⟨h1, h0, h1', h2, hsent⟩ := hstate
      refine ⟨t, mtr_of_foldlM h, h1, fun k => ?_, hsent⟩
      fin_cases k
      · exact h0
      · exact h1'
      · exact h2

/-- The bound of the theorem for three processes: `2 · 3 · ⌊log₂ 3⌋ + 3 = 9`. -/
example : 2 * (2 + 1) * Nat.log 2 (2 + 1) + (2 + 1) = 9 := by decide

/-- The theorem on the election run: process `1` has the largest initial value, the run has at
most `9` deliveries, and at most `9` messages were sent; it has `8` of each. -/
example : (∀ m, vals m ≤ vals 1) ∧ schedule.length ≤ 9 ∧ schedule.length = 8 ∧
    ∃ t, Reachable vals t ∧ t.sent ≤ 9 ∧ t.sent = 8 := by
  obtain ⟨t, hm, h1, -, hsent⟩ := run_schedule
  obtain ⟨hel, -, -, -, hmsg, hdel⟩ := peterson_message_complexity (v := vals) (by decide)
  have hlog : Nat.log 2 (2 + 1) = 1 := by decide
  have hlen := hdel schedule t hm
  have hs := hmsg t ⟨schedule, hm⟩
  rw [hlog] at hlen hs
  exact ⟨hel t ⟨schedule, hm⟩ 1 h1, hlen, rfl, t, ⟨schedule, hm⟩, hs, hsent⟩

/-- Of the three processes, which all started phase `1`, one started phase `2`. -/
example : ∃ t, Reachable vals t ∧ (Finset.univ.filter fun k => 1 ≤ t.phase k).card = 3 ∧
    (Finset.univ.filter fun k => 2 ≤ t.phase k).card = 1 := by
  cases h : schedule.foldlM (deliver vals) (initial vals) with
  | none =>
      have : (schedule.foldlM (deliver vals) (initial vals)).isSome = true := by decide
      rw [h] at this
      exact absurd this (by decide)
  | some t =>
      have hcard : (schedule.foldlM (deliver vals) (initial vals)).map
          (fun s => ((Finset.univ.filter fun k => 1 ≤ s.phase k).card,
            (Finset.univ.filter fun k => 2 ≤ s.phase k).card)) = some (3, 1) := by
        decide
      rw [h] at hcard
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcard
      exact ⟨t, ⟨schedule, mtr_of_foldlM h⟩, hcard.1, hcard.2⟩

/-- On a ring of one process, the initial message elects it: one message, the bound
`2 · 1 · ⌊log₂ 1⌋ + 1 = 1`. -/
example : (deliver (![5] : Fin 1 → ℕ) (initial ![5]) 0).map (fun s => (s.mode 0, s.sent)) =
    some (.elected, 2 * (0 + 1) * Nat.log 2 (0 + 1) + (0 + 1)) := by
  decide

end Cslib.Distributed.PetersonElection.MessageComplexityTests
