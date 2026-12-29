/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    totalTardinessWithReleaseTimesDec := satDec_polyManyOneRed_totalTardinessWithReleaseTimes

-- Two identical lengths fill opposite gaps. The first task alone uses the full budget.
example : totalTardinessWithReleaseTimesDec
    (bitEncode (([(4, 2, 4), (2, 0, 8), (2, 0, 8)], 2) : TotalTardinessWithReleaseTimesInstance)) =
      true := by
  classical
  simp only [totalTardinessWithReleaseTimesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun i => [2, 0, 6].get i, ?_, ?_, ?_⟩
  · unfold IsOneProcessorSchedule
    decide
  · decide
  · decide

-- The same total length in one indivisible job cannot fit on either side.
example : ¬ TotalTardinessWithReleaseTimesFeasible ([(4, 2, 4), (4, 0, 8)], 2) := by
  rintro ⟨σ, hs, hr, hcost⟩
  have hrel : 2 ≤ σ 0 := hr 0
  rw [Finset.sum_filter_of_ne (by intros; omega)] at hcost
  change (∑ i : Fin 2, (σ i + 4 - deadline ([(4, 2, 4), (4, 0, 8)], 2) i)) ≤ 2 at hcost
  rw [Fin.sum_univ_two] at hcost
  change σ 0 + 4 - 4 + (σ 1 + 4 - 8) ≤ 2 at hcost
  rcases lt_or_gt_of_ne (hs.1.ne (by decide : (0 : Fin 2) ≠ 1)) with h | h
  · have : σ 0 + 4 ≤ σ 1 := hs.2 1 0 h
    omega
  · have : σ 1 + 4 ≤ σ 0 := hs.2 0 1 h
    omega

end MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes
