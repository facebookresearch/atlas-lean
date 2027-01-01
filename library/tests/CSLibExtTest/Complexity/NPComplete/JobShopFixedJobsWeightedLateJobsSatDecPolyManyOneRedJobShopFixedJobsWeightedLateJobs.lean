/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsSatDecPolyManyOneRedJobShopFixedJobsWeightedLateJobs
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to job shop with a fixed number of jobs

The reduction preserves acceptance of a satisfiable formula and rejection of contradictory
clauses and malformed input, including when the fixed job count allows padding.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace JobShopFixedJobsWeightedLateJobsSatDecPolyManyOneRedJobShopFixedJobsWeightedLateJobs

open MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

private def twoClauses : CNF := [[(0, true), (1, false)], [(1, true)]]

private def contradiction : CNF := [[(0, true)], [(0, false)]]

private theorem accepted : satDec (encodeCNF twoClauses) = true := by
  rw [satDec_encodeCNF]
  exact ⟨fun _ => true, by simp [twoClauses]⟩

private theorem rejected : satDec (encodeCNF contradiction) = false := by
  rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  simp [contradiction, CNFSat]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    jobShopFixedJobsWeightedLateJobsDec 3 (f (encodeCNF twoClauses)) = true ∧
    jobShopFixedJobsWeightedLateJobsDec 3 (f (encodeCNF contradiction)) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_jobShopFixedJobsWeightedLateJobs 3 (by decide)
  exact ⟨f, hf, (h _).symm.trans accepted, (h _).symm.trans rejected⟩

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    jobShopFixedJobsWeightedLateJobsDec 5 (f (encodeCNF twoClauses)) = true ∧
    jobShopFixedJobsWeightedLateJobsDec 5 (f (encodeCNF contradiction)) = false ∧
    jobShopFixedJobsWeightedLateJobsDec 5 (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_jobShopFixedJobsWeightedLateJobs 5 (by decide)
  exact ⟨f, hf, (h _).symm.trans accepted, (h _).symm.trans rejected,
    (h _).symm.trans (satDec_of_decodeCNF_eq_none rfl)⟩

end JobShopFixedJobsWeightedLateJobsSatDecPolyManyOneRedJobShopFixedJobsWeightedLateJobs
end CSLibExtTest.Complexity.NPComplete
