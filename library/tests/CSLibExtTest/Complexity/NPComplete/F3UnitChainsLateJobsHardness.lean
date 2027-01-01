/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsHardness
import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to the unit-time three-machine flow shop with chains
-/

namespace CSLibExtTest.Complexity.NPComplete.F3UnitChainsLateJobsHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs

-- The reduction and membership in NP are about the same problem and give its NP-completeness.
example : NPComplete f3UnitChainsLateJobsDec :=
  .mk f3UnitChainsLateJobs_mem_NP (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_f3UnitChainsLateJobs)

-- One reduction accepts a satisfiable formula and rejects a contradictory one, a formula with an
-- empty clause and a bit string that encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    f3UnitChainsLateJobsDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    (∀ φ ∈ [[[(0, true)], [(0, false)]], [[(0, true)], []]],
      f3UnitChainsLateJobsDec (f (encodeCNF φ)) = false) ∧
    f3UnitChainsLateJobsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_f3UnitChainsLateJobs
  refine ⟨f, hf, ?_, fun φ hφ => ?_, ?_⟩ <;> rw [← h]
  · rw [DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun x => x == 1, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl <;> simp [CNFSat]
  · exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.F3UnitChainsLateJobsHardness
