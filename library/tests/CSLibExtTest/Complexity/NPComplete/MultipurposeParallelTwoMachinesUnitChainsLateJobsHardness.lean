/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsHardness
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsMultipurposeParallelTwoMachinesUnitChainsLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to unit chains on two multipurpose machines with late jobs -/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsHardness

open Finset
open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs

-- The reduction and the membership proof concern the same decision problem.
example : NPComplete multipurposeParallelTwoMachinesUnitChainsLateJobsDec :=
  NPComplete.mk multipurposeParallelTwoMachinesUnitChainsLateJobs_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsLateJobs)

-- One polynomial-time map handles a unit clause, two opposing unit clauses and an unfinished
-- clause count.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    multipurposeParallelTwoMachinesUnitChainsLateJobsDec (f (encodeCNF [[(0, true)]])) = true ∧
    multipurposeParallelTwoMachinesUnitChainsLateJobsDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    multipurposeParallelTwoMachinesUnitChainsLateJobsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsLateJobs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp := hv [(0, true)] (by simp)
    have hn := hv [(0, false)] (by simp)
    simp at hp hn
    exact Bool.false_ne_true (hn.symm.trans hp)
  · have bad : [true] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he, show decodeCNF [true] = none from rfl] at hd
      contradiction
    simp [← h, satDec, bad]

-- Two chains in conflict, of which one is to be chosen.
example : selection (List.range 2) 1 [(0, 1)] =
    (((2, List.replicate 6 [(1, [1])], 5), [(0, 1), (1, 2), (3, 4), (4, 5)]),
      [0, 0, 3, 0, 0, 3]) :=
  rfl

-- One of the two chains can meet its due date, but not both.
example : MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible
    (selection (List.range 2) 1 [(0, 1)]) :=
  (feasible_selection_iff (by decide) (by decide)).mpr ⟨{0}, by decide, by decide, by decide⟩

example : ¬ MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible
    (selection (List.range 2) 2 [(0, 1)]) := by
  rw [feasible_selection_iff (by decide) (by decide)]
  rintro ⟨A, hA, hcard, h⟩
  have hA : A = range 2 := eq_of_subset_of_card_le hA (by simp [hcard])
  subst hA
  exact absurd (h 0 (by decide)) (by decide)

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsHardness
