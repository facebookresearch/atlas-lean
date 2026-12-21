/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DeadlockExposurePacketSwitchingDeadlockExposurePacketSwitchingMemNP
import Mathlib.Tactic.IntervalCases

/-! # Tests for deadlock exposure in packet switching networks -/

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching

open BitstringEncoding

private def blocked : DeadlockExposurePacketSwitchingInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], [1, 1, 1], [[0, 1, 2], [1, 0, 2], [2, 0]],
    [(0, 2, 2), (1, 2, 1), (2, 0, 0)])

private theorem blocked_wellFormed : WellFormed blocked := by
  refine ⟨⟨by decide, ?_⟩, by decide, ?_, by decide, ?_, by decide, ?_, ?_⟩
  · intro e he
    change e ∈ [(0, 1), (1, 2), (0, 2)] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · intro n hn
    change n ∈ [1, 1, 1] at hn
    have : n = 1 := by simpa using hn
    omega
  · intro r hr
    change r ∈ [[0, 1, 2], [1, 0, 2], [2, 0]] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [blocked, List.isChain_cons_cons, List.nodup_cons]
  · intro e he
    change e ∈ [(0, 2, 2), (1, 2, 1), (2, 0, 0)] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨0, by decide, rfl, rfl⟩
    · exact ⟨1, by decide, rfl, rfl⟩
    · exact ⟨2, by decide, rfl, rfl⟩
  · intro j hj
    change j < 3 at hj
    interval_cases j
    · exact ⟨(0, 2, 2), by decide, rfl, rfl⟩
    · exact ⟨(1, 2, 1), by decide, rfl, rfl⟩
    · exact ⟨(2, 0, 0), by decide, rfl, rfl⟩

private theorem blocked_state : IsDeadlockState blocked [(0, 0), (1, 0)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide
  · intro v hv
    change v < 3 at hv
    interval_cases v <;> decide
  · intro j hj
    change j < 3 at hj
    interval_cases j <;> decide
  · intro j hj
    change j < 3 at hj
    interval_cases j <;> decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide

-- Both source-buffer and window saturation prevent injections in this example.
example : deadlockExposurePacketSwitchingDec (bitEncode blocked) = true := by
  simpa only [deadlockExposurePacketSwitchingDec, bitDecode_bitEncode, decide_eq_true_eq] using
    (show WellFormed blocked ∧ DeadlockExposurePacketSwitchingFeasible blocked from
      ⟨blocked_wellFormed, [(0, 0), (1, 0)], blocked_state⟩)

-- The theorem provides a bounded accepting certificate for the concrete deadlock.
example :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      Cslib.Complexity.IsPolyTime R ∧
        ∃ w, w.length ≤ p.eval (bitEncode blocked).length ∧ R (bitEncode blocked, w) = true := by
  obtain ⟨p, R, hR, hiff⟩ := deadlockExposurePacketSwitching_mem_NP
  refine ⟨p, R, hR, (hiff _).mp ?_⟩
  simpa only [deadlockExposurePacketSwitchingDec, bitDecode_bitEncode, decide_eq_true_eq] using
    (show WellFormed blocked ∧ DeadlockExposurePacketSwitchingFeasible blocked from
      ⟨blocked_wellFormed, [(0, 0), (1, 0)], blocked_state⟩)

private def singletonRoute : DeadlockExposurePacketSwitchingInstance :=
  (1, [], [1], [[0]], [(0, 0, 1)])

private theorem singletonRoute_infeasible : ¬DeadlockExposurePacketSwitchingFeasible
    singletonRoute := by
  rintro ⟨ps, hd⟩
  have hp : ps = [] := by
    cases ps with
    | nil => rfl
    | cons q qs =>
      have hq : q ∈ q :: qs := by simp
      obtain ⟨hr, hk⟩ := hd.1 q hq
      change q.1 < 1 at hr
      have hzero : q.1 = 0 := by omega
      rw [hzero] at hk
      change q.2 < 1 at hk
      have hkzero : q.2 = 0 := by omega
      exfalso
      apply hd.2.2.2.2.1 q hq
      rw [hzero, hkzero]
      rfl
  subst ps
  exact (show ¬(_ ∨ _) from by decide) (hd.2.2.2.1 0 (by decide))

example : deadlockExposurePacketSwitchingDec (bitEncode singletonRoute) = false := by
  simp only [Bool.eq_false_iff, ne_eq, deadlockExposurePacketSwitchingDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact fun h => singletonRoute_infeasible h.2

example : deadlockExposurePacketSwitchingDec (bitEncode
    ((1, [], [0], [[0]], [(0, 0, 0)]) : DeadlockExposurePacketSwitchingInstance)) = false := by
  simp only [Bool.eq_false_iff, ne_eq, deadlockExposurePacketSwitchingDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  intro h
  exact (Nat.lt_irrefl 0) (h.1.2.2.1 0 (by decide))

example : deadlockExposurePacketSwitchingDec [true] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching
