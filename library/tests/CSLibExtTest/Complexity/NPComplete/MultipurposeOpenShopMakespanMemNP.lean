/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopMakespanMemNP

/-! # Boundary cases for the multipurpose open shop verifier -/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeOpenShopMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MultipurposeOpenShopMakespan
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeFlowShopThreeJobs (processingTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)

-- Machine 3 exceeds the deadline 2. The second operation occupies the empty interval
-- [1, 1) inside [0, 2), on the same machine and in the same job.
private abbrev emptyInterval : MultipurposeOpenShopMakespanInstance :=
  (4, [[3], [1, 3]], [[2, 0]], 2)

-- The two lists describe the same machine set, even though their order and lengths differ.
private abbrev repeatedStage : MultipurposeOpenShopMakespanInstance :=
  (4, [[3, 1], [1, 3, 1]], [], 0)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode emptyInterval).length ∧
      R (bitEncode emptyInterval, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode repeatedStage).length →
      R (bitEncode repeatedStage, w) = false) := by
  obtain ⟨p, R, hR, spec⟩ := multipurposeOpenShopMakespan_mem_NP
  refine ⟨p, R, hR, (spec _).mp ?_, fun w hw => ?_⟩
  · simp only [multipurposeOpenShopMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by unfold WellFormed StagesWellFormed; decide, fun _ s => s.val, fun _ _ => 3, ?_, ?_⟩
    · unfold IsMPMOpenShopSchedule processingTime
      decide
    · unfold completionTime processingTime
      decide
  · apply Bool.eq_false_iff.mpr
    intro h
    have bad := (spec _).mpr ⟨w, hw, h⟩
    simp only [multipurposeOpenShopMakespanDec, bitDecode_bitEncode, decide_eq_true_eq] at bad
    exact (by unfold WellFormed StagesWellFormed; decide : ¬WellFormed repeatedStage) bad.1

end CSLibExtTest.Complexity.NPComplete.MultipurposeOpenShopMakespanMemNP
