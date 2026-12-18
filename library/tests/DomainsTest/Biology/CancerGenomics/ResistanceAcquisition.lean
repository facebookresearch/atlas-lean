/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ResistanceAcquisition
import Mathlib.Tactic.NormNum

/-!
# Tests for resistance acquisition

These examples apply `WantedExt.Biology.ResistanceAcquisitionWanted.acquisition_approx`
with positive initial population at positive time, and with zero initial population.
The positive case checks a birth count of four and nontrivial numerical bounds.
-/

namespace DomainsTest.Biology.CancerGenomics.ResistanceAcquisition

open WantedExt.Biology.ResistanceAcquisitionWanted

example : birthCount 2 1 (Real.log 2) 1 = 4 ∧
    acquisitionProb 2 1 (1 / 16) (Real.log 2) 1 = 14911 / 65536 ∧
    (1 : ℝ) / 5 ≤ acquisitionProb 2 1 (1 / 16) (Real.log 2) 1 ∧
    acquisitionProb 2 1 (1 / 16) (Real.log 2) 1 ≤ 1 / 4 := by
  obtain ⟨hB, hlo, hhi⟩ := acquisition_approx 2 1 (1 / 16) (Real.log 2) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Real.log_nonneg (by norm_num))
  norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hB
  have hR : acquisitionProb 2 1 (1 / 16) (Real.log 2) 1 = 14911 / 65536 := by
    rw [acquisitionProb, hB]
    norm_num [← Real.rpow_natCast]
  norm_num [hB] at hlo hhi
  exact ⟨hB, hR, hlo, hhi⟩

example : birthCount 2 1 (Real.log 2) 0 = 0 ∧
    acquisitionProb 2 1 (1 / 16) (Real.log 2) 0 = 0 ∧
    (0 : ℝ) ≤ acquisitionProb 2 1 (1 / 16) (Real.log 2) 0 ∧
    acquisitionProb 2 1 (1 / 16) (Real.log 2) 0 ≤ 0 := by
  obtain ⟨hB, hlo, hhi⟩ := acquisition_approx 2 1 (1 / 16) (Real.log 2) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Real.log_nonneg (by norm_num))
  norm_num at hB
  refine ⟨hB, ?_, ?_, ?_⟩
  · simp [acquisitionProb, hB]
  · simpa [hB] using hlo
  · simpa [hB] using hhi

end DomainsTest.Biology.CancerGenomics.ResistanceAcquisition
