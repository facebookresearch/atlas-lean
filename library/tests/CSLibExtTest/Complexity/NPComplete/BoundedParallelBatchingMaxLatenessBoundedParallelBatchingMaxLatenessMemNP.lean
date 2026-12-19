/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLatenessBoundedParallelBatchingMaxLatenessMemNP

/-!
# Tests for bounded parallel batching with maximum lateness

A single polynomial-time verifier must distinguish schedules meeting their deadlines
from impossible schedules, malformed instances and failed decodings.
-/

namespace CSLibExtTest.BoundedParallelBatchingMaxLateness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness
open MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion
  (BoundedParallelBatchingReleaseCompletionInstance IsBatchSequence batchLength completion numJobs
    proc)

private abbrev Inst := BoundedParallelBatchingReleaseCompletionInstance

private def tight : Inst := (2, [(3, 2), (2, 2), (4, 6)], 1)
private def late : Inst := (2, [(3, 1), (2, 2), (4, 6)], 1)
private def malformed : Inst := (3, [(3, 2), (2, 2), (4, 6)], 1)

private def batch (j : Fin 3) := if j.val < 2 then 0 else 1

private theorem accepted : boundedParallelBatchingMaxLatenessDec (bitEncode tight) = true := by
  simp only [boundedParallelBatchingMaxLatenessDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, batch, fun k => 3 * k, ?_, ?_, ?_⟩
  · show ∀ j j' : Fin 3, batch j < batch j' →
      3 * batch j + batchLength (proc tight) batch (batch j) ≤ 3 * batch j'
    decide
  · intro k
    by_cases h : k = 0
    · subst k
      decide
    by_cases h' : k = 1
    · subst k
      decide
    have hn (j : Fin (numJobs tight)) : batch j ≠ k := by
      unfold batch
      split <;> omega
    simp [hn]
  · show ∀ j : Fin 3, 3 * batch j + batchLength (proc tight) batch (batch j) ≤ dueDate tight j + 1
    decide

private theorem rejected : boundedParallelBatchingMaxLatenessDec (bitEncode late) = false := by
  classical
  simp only [boundedParallelBatchingMaxLatenessDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, B, S, -, -, hd⟩
  have h := hd ⟨0, by decide⟩
  have hp : 3 ≤ batchLength (proc late) B (B ⟨0, by decide⟩) :=
    Finset.le_sup (f := proc late) (b := ⟨0, by decide⟩) (by simp)
  unfold completion at h
  change _ + _ ≤ 1 + 1 at h
  omega

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode tight).length ∧ R (bitEncode tight, w)) ∧
    ∀ x ∈ [bitEncode late, bitEncode malformed, []], ∀ w : List Bool,
      w.length ≤ p.eval x.length → R (x, w) = false := by
  classical
  obtain ⟨p, R, hR, spec⟩ := boundedParallelBatchingMaxLateness_mem_NP
  refine ⟨p, R, hR, (spec _).mp accepted, ?_⟩
  intro x hx w hw
  apply Bool.eq_false_iff.mpr
  intro he
  have hy := (spec x).mpr ⟨w, hw, he⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · simp [rejected] at hy
  · simp only [boundedParallelBatchingMaxLatenessDec, bitDecode_bitEncode, decide_eq_true_eq] at hy
    exact absurd hy.1.2.1 (by decide)
  · have hn : bitDecode (α := Inst) [] = none := rfl
    simp [boundedParallelBatchingMaxLatenessDec, hn] at hy

end CSLibExtTest.BoundedParallelBatchingMaxLateness
