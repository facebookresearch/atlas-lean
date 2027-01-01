/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardinessHardness
import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardinessMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Hardness tests for job shop with `k` jobs and total weighted tardiness

The shops of short lists of numbers, a schedule of the smallest one, lists with and without a split
into two halves of equal sum, and the answers that one map preserves.
-/

namespace CSLibExtTest.Complexity.NPComplete.JobShopFixedJobsWeightedTardinessHardness

open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness
open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionFeasible)

/-! ### The shop of a list -/

-- The list `[1]` has the items `0` and `2`, so its three jobs have two rounds of `21` time units.
example : shopOf 3 [1] =
    ((8, [[(6, 5), (1, 1), (14, 5), (6, 7), (1, 1), (14, 7)],
      [(14, 6), (1, 2), (6, 6), (14, 8), (1, 2), (6, 8)],
      [(1, 6), (1, 5), (8, 3), (3, 8), (3, 7), (8, 3)]], 0),
      [(18, 61, 1), (0, 43, 1), (14, 57, 1)], []) := by
  decide

-- For `k = 5` there are two more jobs, of one operation each.
example : (shopOf 5 [1]).1.2.1 = (shopOf 3 [1]).1.2.1 ++ [[(1, 4)], [(1, 4)]] ∧
    (shopOf 5 [1]).2.1 = (shopOf 3 [1]).2.1 ++ [(0, 5, 1), (0, 5, 1)] := by
  decide

-- The empty list has the item `0` alone. Its jobs, released at `9`, `0` and `7`, meet their due
-- dates `20`, `11` and `18` with these start times.
example : JobShopFixedJobsWeightedTardinessFeasible (shopOf 3 []) :=
  ⟨fun t => ([[9, 12, 13], [0, 7, 8], [7, 8, 9]].getD t.1 []).getD t.2 0,
    fun j => [20, 11, 13].getD j 0, ⟨by decide, by decide, by decide, by decide, by decide,
      fun _ _ h => absurd h List.not_mem_nil⟩, by decide⟩

/-! ### Lists with and without two halves of equal sum -/

private theorem dec_shopOf {k : ℕ} (hk : 3 ≤ k) (xs : List ℕ) :
    jobShopFixedJobsWeightedTardinessDec k (bitEncode (shopOf k xs)) = true ↔
      PartitionFeasible xs := by
  simp [jobShopFixedJobsWeightedTardinessDec, shopOf_iff hk]

-- `3 = 1 + 2`.
example : jobShopFixedJobsWeightedTardinessDec 3 (bitEncode (shopOf 3 [1, 3, 2])) = true ∧
    jobShopFixedJobsWeightedTardinessDec 4 (bitEncode (shopOf 4 [1, 3, 2])) = true :=
  ⟨(dec_shopOf (by decide) _).mpr ⟨[3], by decide, rfl⟩,
    (dec_shopOf (by decide) _).mpr ⟨[3], by decide, rfl⟩⟩

-- The total of `[1, 3]` is even, but no part has sum `2`; the total of `[1, 0]` is odd.
example : jobShopFixedJobsWeightedTardinessDec 3 (bitEncode (shopOf 3 [1, 3])) = false ∧
    jobShopFixedJobsWeightedTardinessDec 3 (bitEncode (shopOf 3 [1, 0])) = false := by
  simp only [Bool.eq_false_iff, ne_eq, dec_shopOf (le_refl 3)]
  constructor <;> rintro ⟨s, hs, h⟩ <;> rw [← List.mem_sublists] at hs <;> revert s <;> decide

/-! ### The reduction from SAT -/

-- One polynomial-time map sends the empty formula to a yes-instance, and the formula with one
-- empty clause and the empty bit string, which encodes no formula, to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    jobShopFixedJobsWeightedTardinessDec 3 (f (encodeCNF [])) = true ∧
    jobShopFixedJobsWeightedTardinessDec 3 (f (encodeCNF [[]])) = false ∧
    jobShopFixedJobsWeightedTardinessDec 3 (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_jobShopFixedJobsWeightedTardiness 3 le_rfl
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    exact fun ⟨v, hv⟩ => by simp at hv
  · exact satDec_of_decodeCNF_eq_none (by decide)

-- The problem is NP-complete for every number `k ≥ 3` of jobs.
example (k : ℕ) (hk : 3 ≤ k) : NPComplete (jobShopFixedJobsWeightedTardinessDec k) :=
  NPComplete.mk (jobShopFixedJobsWeightedTardiness_mem_NP k hk)
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      (satDec_polyManyOneRed_jobShopFixedJobsWeightedTardiness k hk))

end CSLibExtTest.Complexity.NPComplete.JobShopFixedJobsWeightedTardinessHardness
