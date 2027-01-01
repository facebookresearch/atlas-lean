/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.TwoStepTISScore
public import DomainsTest.Biology.Transcriptomics.RibosomePSiteOffset

/-! # TIS scores for a corrected bin, a plateau, and tied end frequencies -/

namespace DomainsTest.Biology.Transcriptomics.RibosomePSiteOffset

open Domains.Biology.Transcriptomics.RibosomePSiteOffset

-- The winning 3' offset is already attained on the length-seven plateau.
example : ∃ c, IsTwoStepEstimate 2 reads₁ t5₁ t3₁ 5 3 c := by
  apply exists_isTwoStepEstimate_iff.mpr
  refine ⟨by decide, by decide, isMode_t5₁, isMode_t3₁, fun r hr hk hn => ?_⟩
  have h8 : r.length = 8 := by revert r; decide
  rw [h8]
  exact ⟨4, by decide⟩

-- A tie selects the 5' end. Even after the length ten correction the denominator is positive.
example : 0 < ∑ x ∈ tisWindowFrame,
    (pSiteProfile .fivePrime c₃ (reads₃.filter (Read.Retained 2)) x : ℚ) := by
  let f := pSiteProfile .fivePrime c₃ (reads₃.filter (Read.Retained 2))
  have h : IsTwoStepTISScore 2 reads₃ f (tisAccuracyScore fun x => (f x : ℚ)) :=
    ⟨t5₃, t3₃, 4, 4, c₃, isTwoStepEstimate₃, rfl, rfl⟩
  exact h.spec.2.1

-- Without retained reads there can be no winning mode or assignment.
example (f : ℤ → ℕ) (s : ℚ) : ¬ IsTwoStepTISScore 0 0 f s := by
  rintro ⟨_, _, _, _, _, h, _⟩
  simpa [readOffsets] using h.mode5.1

end DomainsTest.Biology.Transcriptomics.RibosomePSiteOffset
