/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsMemNP

/-!
# Certificates for the three-job multipurpose flow shop

These examples use the verifier supplied by NP membership. An empty time interval can share
its machine with a running operation. Repeating a machine index does not make a new stage set.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeFlowShopThreeJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs
open MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan
  (IsMPMFlowShopSchedule StagesWellFormed completionTime)

private def emptyIntervals : MultipurposeFlowShopThreeJobsInstance :=
  (1, [[0]], [[2], [0], [0]], 2)

private def repeatedSet : MultipurposeFlowShopThreeJobsInstance :=
  (1, [[0], [0, 0]], [[0, 0], [0, 0], [0, 0]], 0)

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode emptyIntervals).length ∧
      v (bitEncode emptyIntervals, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode repeatedSet).length →
      v (bitEncode repeatedSet, w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → v ([true], w) = false := by
  obtain ⟨p, v, hv, h⟩ := multipurposeFlowShopThreeJobs_mem_NP
  refine ⟨p, v, hv, (h _).mp ?_, ?_, ?_⟩
  · simp only [multipurposeFlowShopThreeJobsDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by unfold WellFormed StagesWellFormed; decide,
      fun j _ => if j.val = 0 then 0 else 1, fun _ _ => ⟨0, by decide⟩, ?_, ?_⟩
    · unfold IsMPMFlowShopSchedule processingTime
      decide
    · unfold completionTime processingTime
      decide
  · intro w hw
    by_contra! he
    have hy := (h (bitEncode repeatedSet)).mpr ⟨w, hw, by simpa using he⟩
    have hm : ¬ WellFormed repeatedSet := by unfold WellFormed StagesWellFormed; decide
    simp [multipurposeFlowShopThreeJobsDec, hm] at hy
  · intro w hw
    by_contra! he
    have hy := (h [true]).mpr ⟨w, hw, by simpa using he⟩
    have hm : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) [true] = none := rfl
    simp [multipurposeFlowShopThreeJobsDec, hm] at hy

end CSLibExtTest.Complexity.NPComplete.MultipurposeFlowShopThreeJobsMemNP
