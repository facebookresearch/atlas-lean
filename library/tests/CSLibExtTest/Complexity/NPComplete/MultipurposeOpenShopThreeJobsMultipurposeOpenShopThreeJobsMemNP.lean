/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopThreeJobsMultipurposeOpenShopThreeJobsMemNP

/-!
# Three-job multipurpose open-shop certificates

The verifier accepts a schedule that uses different stage orders for different jobs.
It rejects inputs with the wrong number of jobs, an infeasible deadline, or broken framing.
-/

namespace CSLibExtTest.Complexity.NPComplete

namespace MultipurposeOpenShopThreeJobsMultipurposeOpenShopThreeJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MultipurposeOpenShopThreeJobs
open MultipurposeFlowShopThreeJobs
  (MultipurposeFlowShopThreeJobsInstance processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)

private abbrev threeJobs : MultipurposeFlowShopThreeJobsInstance :=
  (2, [[0, 1], [0]], [[2, 1], [1, 2], [1, 1]], 4)

private abbrev twoJobs : MultipurposeFlowShopThreeJobsInstance :=
  (2, [[0, 1], [0]], [[2, 1], [1, 2]], 4)

private abbrev shortDeadline : MultipurposeFlowShopThreeJobsInstance :=
  (threeJobs.1, threeJobs.2.1, threeJobs.2.2.1, 1)

private theorem accepts_threeJobs :
    multipurposeOpenShopThreeJobsDec (bitEncode threeJobs) = true := by
  simp only [multipurposeOpenShopThreeJobsDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hw : WellFormed threeJobs := by
    unfold WellFormed MultipurposeFlowShopThreeJobs.WellFormed StagesWellFormed
    decide
  refine ⟨hw, fun j s => ?_, fun _ s => if s.val = 0 then 1 else 0, ?_, ?_⟩
  · exact if s.val = 0 then (if j.val = 0 then 1 else if j.val = 1 then 0 else 3)
      else if j.val = 0 then 0 else if j.val = 1 then 2 else 1
  · unfold IsMPMOpenShopSchedule processingTime
    decide
  · unfold completionTime processingTime
    decide

open Classical in
private theorem rejects_twoJobs : multipurposeOpenShopThreeJobsDec (bitEncode twoJobs) = false := by
  have h : ¬(WellFormed twoJobs ∧ MultipurposeOpenShopThreeJobsFeasible twoJobs) :=
    fun h => (by decide : ¬twoJobs.2.2.1.length = 3) h.1.1.2.1
  simp only [multipurposeOpenShopThreeJobsDec, bitDecode_bitEncode]
  exact decide_eq_false h

open Classical in
private theorem rejects_shortDeadline :
    multipurposeOpenShopThreeJobsDec (bitEncode shortDeadline) = false := by
  have hno : ¬(WellFormed shortDeadline ∧ MultipurposeOpenShopThreeJobsFeasible shortDeadline) := by
    rintro ⟨_, σ, _, _, hk⟩
    have h : σ 0 0 + processingTime shortDeadline 0 0 ≤ shortDeadline.2.2.2 :=
      Finset.sup_le_iff.mp (hk 0) 0 (Finset.mem_univ _)
    change σ 0 0 + 2 ≤ 1 at h
    omega
  simp only [multipurposeOpenShopThreeJobsDec, bitDecode_bitEncode]
  exact decide_eq_false hno

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode threeJobs).length ∧
      R (bitEncode threeJobs, w) = true) ∧
    ∀ x ∈ [bitEncode twoJobs, bitEncode shortDeadline, [true]], ∀ w : List Bool,
      w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, spec⟩ := multipurposeOpenShopThreeJobs_mem_NP
  refine ⟨p, R, hR, (spec _).mp accepts_threeJobs, ?_⟩
  intro x hx w hw
  have hno : multipurposeOpenShopThreeJobsDec x = false := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact rejects_twoJobs
    · exact rejects_shortDeadline
    · rfl
  exact Bool.eq_false_iff.mpr (fun h => Bool.eq_false_iff.mp hno ((spec _).mpr ⟨w, hw, h⟩))

end MultipurposeOpenShopThreeJobsMultipurposeOpenShopThreeJobsMemNP

end CSLibExtTest.Complexity.NPComplete
