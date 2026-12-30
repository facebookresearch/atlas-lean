/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMJobShopScheduleCheck

/-!
# Tests for the polynomial-time check of multipurpose job-shop schedules
-/

namespace CSLibExtTest.Complexity.NPComplete.MPMJobShopScheduleCheck

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling (JobShopSchedulingInstance)
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs (MPMJobShopInstance
  IsMPMJobShopSchedule)
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop (Covers Covers_iff key
  key_eq)
open MetaMathlibExt.Complexity.NPComplete.MPMJobShopScheduleCheck

-- One job: a unit operation on machine `1`, then a unit operation on machine `2`.
local notation "shop" => ((2, [[(1, [1]), (1, [2])]], 0) : MPMJobShopInstance)

-- The second operation starts when the first one completes.
example : scheduleCheck (bitEncode [[(1, [1]), (1, [2])]]) (bitEncode [0, 1, 2])
    (bitEncode [[(1, 0), (2, 1)]]) = true := by
  rw [scheduleCheck_iff (i := shop) (bitDecode_bitEncode _) (bitDecode_bitEncode _)
    (bitDecode_bitEncode _)]
  refine ⟨(Covers_iff _ _).mpr (by decide +kernel), .cons rfl .nil, ?_⟩
  unfold IsMPMJobShopSchedule
  decide +kernel

-- Starting the second operation at time `0` breaks the order of the job.
example : scheduleCheck (bitEncode [[(1, [1]), (1, [2])]]) (bitEncode [0, 1, 2])
    (bitEncode [[(1, 0), (2, 0)]]) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨-, -, -, -, hc⟩ := (scheduleCheck_iff (i := shop) (bitDecode_bitEncode _)
    (bitDecode_bitEncode _) (bitDecode_bitEncode _)).mp h
  exact absurd (hc ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl) (by decide +kernel)

-- A table with a missing row does not have the shape of the jobs.
example : scheduleCheck (bitEncode [[(1, [1]), (1, [2])]]) (bitEncode [0, 1, 2]) (bitEncode ([] :
    List (List (ℕ × ℕ)))) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨-, hs, -⟩ := (scheduleCheck_iff (i := shop) (bitDecode_bitEncode _)
    (bitDecode_bitEncode _) (bitDecode_bitEncode _)).mp h
  exact absurd hs.length_eq (by decide +kernel)

-- The unfolding lemmas of the reused task loop.
example : key (i := ((3, [[(2, 1)]], 4) : JobShopSchedulingInstance))
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ = delimit (encodeNat 0) ++ encodeNat 0 :=
  key_eq _

example : Covers [0, 1] ((3, [[(2, 1)]], 4) : JobShopSchedulingInstance) :=
  (Covers_iff _ _).mpr (by decide +kernel)

end CSLibExtTest.Complexity.NPComplete.MPMJobShopScheduleCheck
