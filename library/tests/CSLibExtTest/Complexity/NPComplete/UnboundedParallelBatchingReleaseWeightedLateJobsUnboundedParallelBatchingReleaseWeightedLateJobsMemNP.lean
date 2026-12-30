/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobsUnboundedParallelBatchingReleaseWeightedLateJobsMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobs

open MetaMathlibExt.BitstringEncoding
open BoundedParallelBatchingReleaseCompletion (batchLength completion)
open UnboundedParallelBatchingReleaseWeightedTardiness
  (UnboundedParallelBatchingReleaseWeightedTardinessInstance Job proc release dueDate weight
    WellFormed)

private abbrev Instance := UnboundedParallelBatchingReleaseWeightedTardinessInstance

-- The longer job sets the common completion time. The shorter job is late in that batch.
private def sample (budget : ℕ) : Instance := ([(3, 2, 5, 7), (1, 2, 4, 2)], budget)

private theorem accepts_sample :
    unboundedParallelBatchingReleaseWeightedLateJobsDec (bitEncode (sample 2)) = true := by
  have hw : WellFormed (sample 2) := by unfold WellFormed sample; decide
  have hf : UnboundedParallelBatchingReleaseWeightedLateJobsFeasible (sample 2) := by
    refine ⟨fun _ => 0, fun _ => 2, fun _ _ h => (Nat.lt_irrefl 0 h).elim, by decide, by decide⟩
  simp [unboundedParallelBatchingReleaseWeightedLateJobsDec, hw, hf]

private theorem rejects_lower_budget :
    unboundedParallelBatchingReleaseWeightedLateJobsDec (bitEncode (sample 1)) = false := by
  have hf : ¬ UnboundedParallelBatchingReleaseWeightedLateJobsFeasible (sample 1) := by
    rintro ⟨B, S, hseq, hr, hK⟩
    let a : Job (sample 1) := ⟨0, by decide⟩
    let b : Job (sample 1) := ⟨1, by decide⟩
    let C := completion (proc (sample 1)) B S
    have hproc (j : Job (sample 1)) : proc (sample 1) j ≤ batchLength (proc (sample 1)) B (B j) :=
      Finset.le_sup (f := proc (sample 1)) (by simp)
    have hCa : S (B a) + 3 ≤ C a := Nat.add_le_add_left (hproc a) _
    have hCb : S (B b) + 1 ≤ C b := Nat.add_le_add_left (hproc b) _
    have ha : 2 ≤ S (B a) := hr a
    have hb : 2 ≤ S (B b) := hr b
    have onTime (j : Job (sample 1)) (hj : 1 < weight (sample 1) j) :
        C j ≤ dueDate (sample 1) j := by
      by_contra! hlate
      have hm : j ∈ Finset.univ.filter (fun k => dueDate (sample 1) k < C k) := by simp [hlate]
      exact (not_lt_of_ge ((Finset.single_le_sum
        (f := weight (sample 1)) (fun _ _ => Nat.zero_le _) hm).trans hK)) hj
    have hda : C a ≤ 5 := onTime a (by decide)
    have hdb : C b ≤ 4 := onTime b (by decide)
    rcases lt_trichotomy (B a) (B b) with h | h | h
    · have hs : C a ≤ S (B b) := hseq a b h
      omega
    · have hs : C a = C b := by simp [C, completion, h]
      omega
    · have hs : C b ≤ S (B a) := hseq b a h
      omega
  simp [unboundedParallelBatchingReleaseWeightedLateJobsDec, hf]

private def malformed : Instance := ([(0, 2, 5, 7), (1, 2, 4, 2)], 2)

private theorem rejects_malformed :
    unboundedParallelBatchingReleaseWeightedLateJobsDec (bitEncode malformed) = false := by
  have h : ¬ WellFormed malformed := by unfold WellFormed malformed; decide
  simp [unboundedParallelBatchingReleaseWeightedLateJobsDec, h]

private theorem rejects_truncated :
    unboundedParallelBatchingReleaseWeightedLateJobsDec [true] = false := by
  have h : bitDecode (α := Instance) [true] = none := rfl
  simp [unboundedParallelBatchingReleaseWeightedLateJobsDec, h]

-- One bounded polynomial-time verifier must accept a certificate for the feasible budget
-- and reject all bounded certificates for the infeasible, malformed, and truncated inputs.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (sample 2)).length ∧ R (bitEncode (sample 2), w)) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (sample 1)).length → R (bitEncode (sample 1), w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode malformed).length → R (bitEncode malformed, w) = false) ∧
    (∀ w, w.length ≤ p.eval [true].length → R ([true], w) = false) := by
  obtain ⟨p, R, hp, hR⟩ := unboundedParallelBatchingReleaseWeightedLateJobs_mem_NP
  have rejects {x : List Bool} (hx : unboundedParallelBatchingReleaseWeightedLateJobsDec x = false)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
    cases he : R (x, w) with
    | false => rfl
    | true => simpa [hx] using (hR x).mpr ⟨w, hw, he⟩
  exact ⟨p, R, hp, (hR _).mp accepts_sample, rejects rejects_lower_budget,
    rejects rejects_malformed, rejects rejects_truncated⟩

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobs
