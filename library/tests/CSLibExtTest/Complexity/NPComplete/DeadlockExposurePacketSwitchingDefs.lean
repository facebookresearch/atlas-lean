/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DeadlockExposurePacketSwitchingDefs

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DeadlockExposurePacketSwitchingInstance) :
    deadlockExposurePacketSwitchingDec (bitEncode i) = true ↔
      WellFormed i ∧ DeadlockExposurePacketSwitchingFeasible i := by
  simp [deadlockExposurePacketSwitchingDec, bitDecode_bitEncode]

/-- Two nodes joined by a link, one buffer each, routes `0 → 1` and `1 → 0`, window `1` each. -/
private abbrev swap : DeadlockExposurePacketSwitchingInstance :=
  (2, [(0, 1)], [1, 1], [[0, 1], [1, 0]], [(0, 1, 1), (1, 0, 1)])

/-- A route's source and destination are its ends, a window defaults to `0`, and a packet
`(ρ, k)` sits at the `k`-th node of route `ρ`. -/
example : source swap 1 = 1 ∧ dest swap 1 = 0 ∧ window swap 0 1 = 1 ∧ window swap 0 0 = 0 ∧
    location swap (1, 1) = 0 ∧ buffers swap 5 = 0 := by
  decide

/-- `swap` is well formed. -/
private theorem swap_wellFormed : WellFormed swap := by
  unfold WellFormed source dest route
  refine ⟨by decide, by decide, by decide, by decide, fun r hr => ?_, by decide, by decide,
    by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by simp⟩

/-- Each node holds a packet that waits for the other node's full buffer: a deadlock. -/
example : deadlockExposurePacketSwitchingDec (bitEncode swap) = true :=
  (dec_bitEncode _).2 ⟨swap_wellFormed, [(0, 0), (1, 0)], by
    unfold IsDeadlockState; decide⟩

/-- One node with one buffer and a route of length one, window `1`. -/
private abbrev single : DeadlockExposurePacketSwitchingInstance := (1, [], [1], [[0]], [(0, 0, 1)])

/-- `single` is well formed. -/
private theorem single_wellFormed : WellFormed single := by
  unfold WellFormed source dest route
  refine ⟨by decide, by decide, by decide, by decide, fun r hr => ?_, by decide, by decide,
    by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  exact ⟨by decide, by decide, by decide, by simp⟩

/-- A packet on a route of length one is at its destination, so the state must be empty; but
the empty state leaves the source both below its window and below its buffer. -/
private theorem single_infeasible : ¬ DeadlockExposurePacketSwitchingFeasible single := by
  rintro ⟨P, hP, -, -, hblock, hlast, -⟩
  match P, hP, hblock, hlast with
  | [], _, hblock, _ => exact absurd (hblock 0 (by decide)) (by decide)
  | q :: _, hP, _, hlast =>
    obtain ⟨h1, h2⟩ := hP q (by simp)
    have hq1 : q.1 = 0 := by change q.1 < 1 at h1; omega
    have hlen : (route single q.1).length = 1 := by rw [hq1]; rfl
    have hl := hlast q (by simp)
    rw [hlen] at h2 hl
    omega

/-- The decision problem rejects the well-formed single node. -/
example : WellFormed single ∧ deadlockExposurePacketSwitchingDec (bitEncode single) = false :=
  ⟨single_wellFormed,
    by simp [deadlockExposurePacketSwitchingDec, bitDecode_bitEncode, single_infeasible]⟩

/-- With no buffer and window `0`, the empty state is a deadlock, but well-formedness requires
positive buffers. -/
example : DeadlockExposurePacketSwitchingFeasible ((1, [], [0], [[0]], [(0, 0, 0)]) :
      DeadlockExposurePacketSwitchingInstance) ∧
    ¬ WellFormed ((1, [], [0], [[0]], [(0, 0, 0)]) : DeadlockExposurePacketSwitchingInstance) :=
  ⟨⟨[], by unfold IsDeadlockState; decide⟩, fun h => absurd h.2.2.1 (by decide)⟩

/-- Malformed: a route along a missing link, and a route without a window. -/
example : ¬ WellFormed ((2, [], [1, 1], [[0, 1]], [(0, 1, 1)]) :
      DeadlockExposurePacketSwitchingInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], [1, 1], [[0, 1]], []) :
      DeadlockExposurePacketSwitchingInstance) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h.2.2.2.2.1 _ (List.mem_singleton_self _)).2.2.2
    simp at this
  · obtain ⟨e, he, -⟩ := h.2.2.2.2.2.2.2 0 (by decide)
    simp at he

/-- A lone continuation bit is a truncated instance encoding. -/
example : deadlockExposurePacketSwitchingDec [true] = false := by
  have h : bitDecode (α := DeadlockExposurePacketSwitchingInstance) [true] = none := rfl
  simp [deadlockExposurePacketSwitchingDec, h]

end MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching
