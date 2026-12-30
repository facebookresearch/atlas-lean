/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsHardness
import CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests of the reduction from SAT to OPEN SHOP `O|p_ij=1;r_i|ΣU_i`

The layout of small instances, item lists with and without a packing, graphs with and without a
3-colouring, and the reduction on formulas and on malformed strings.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitOpenShopReleaseLateJobsHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs
open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
open Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

-- With membership in NP, the reduction gives NP-completeness of the same decision problem.
example : NPComplete unitOpenShopReleaseLateJobsDec :=
  NPComplete.mk unitOpenShopReleaseLateJobs_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_unitOpenShopReleaseLateJobs)

/-! ### The layout of an instance -/

-- One bin of sum `1` for the items `1, 0, 0, 0`: the shift is `2`, the lifted target `9`, and a day
-- has `33` slots. The blocks of the items are its last `9` slots, and the two holes have `12`.
example : lift [1, 0, 0, 0] = 2 ∧ target 1 [1, 0, 0, 0] = 9 ∧ phase [1, 0, 0, 0] 0 = 9 ∧
    mach 1 1 [1, 0, 0, 0] = 33 ∧ hole 1 1 [1, 0, 0, 0] 1 = 12 ∧ hole 1 1 [1, 0, 0, 0] 0 = 12 := by
  decide

-- With an odd number of items, the two holes can differ by one slot.
example : mach 1 0 [0] = 9 ∧ hole 1 0 [0] 1 = 3 ∧ hole 1 0 [0] 0 = 2 := by decide

-- There are `133` jobs, and `4` of them may be late.
example : (tags 1 1 [1, 0, 0, 0]).length = 133 ∧ (sched 1 1 [1, 0, 0, 0]).2.2 = 4 := by
  decide +kernel

-- The late version of the first item starts three slots after the end of the early one, and the
-- meter must end before the blocks of day `2`.
example : window 1 1 [1, 0, 0, 0] (.u 0 0) = (24, 57) ∧
    window 1 1 [1, 0, 0, 0] (.s 0 0) = (60, 93) ∧
      window 1 1 [1, 0, 0, 0] (.meter 0) = (33, 90) := by decide

-- A chain of background jobs with a hole of two slots on day `1`.
example : lane 1 1 2 = [.bg 0 0, .bg 1 2, .bg 2 2, .bg 3 2] := rfl

/-! ### Packings -/

-- The four items fill the bin.
example : UnitOpenShopReleaseLateJobsFeasible (sched 1 1 [1, 0, 0, 0]) :=
  (feasible_iff_exactFourBin (by decide) (by decide) (by decide)).mpr
    ⟨fun _ => 0, by decide, by decide⟩

-- No bin of sum `4` can hold a `3`, since the other items are `3`, `2` and zeros.
example : ¬UnitOpenShopReleaseLateJobsFeasible (sched 2 4 [3, 3, 2, 0, 0, 0, 0, 0]) := by
  rw [feasible_iff_exactFourBin (by decide) (by decide) (by decide)]
  unfold Internal.ExactFourBin
  decide +kernel

-- The items split into two parts of sum `5`, but only into parts of three and five items.
example : ¬UnitOpenShopReleaseLateJobsFeasible (sched 2 5 [5, 1, 1, 1, 1, 1, 0, 0]) := by
  rw [feasible_iff_exactFourBin (by decide) (by decide) (by decide)]
  unfold Internal.ExactFourBin
  decide +kernel

/-! ### Graphs -/

-- A triangle has a 3-colouring.
example : unitOpenShopReleaseLateJobsDec
    (bitEncode (graphImage 3 [(0, 1), (1, 2), (2, 0)])) = true :=
  (dec_graphImage (by decide)).mpr (SimpleGraph.colorable_of_fintype _)

-- The complete graph on four vertices has none.
example : unitOpenShopReleaseLateJobsDec
    (bitEncode (graphImage 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false := by
  rw [Bool.eq_false_iff, Ne, dec_graphImage (by decide)]
  intro h
  have := SimpleGraph.IsClique.card_le_of_colorable (s := Finset.univ)
    (fun u _ v _ huv => by revert u v; simp [Karp.edgeGraph]; decide) h
  simp at this

-- A graph with two vertices, or without edges, gives a shop without jobs.
example : graphImage 2 [(0, 1)] = (1, [], 0) ∧ graphImage 5 [] = (1, [], 0) := by decide

/-! ### Formulas -/

-- The empty formula is accepted; a contradiction, an empty clause and a malformed string are not.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    unitOpenShopReleaseLateJobsDec (f (encodeCNF [])) = true ∧
    unitOpenShopReleaseLateJobsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    unitOpenShopReleaseLateJobsDec (f (encodeCNF [[]])) = false ∧
    unitOpenShopReleaseLateJobsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitOpenShopReleaseLateJobs
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    cases hv0 : v 0 <;> simp [hv0] at hv
  · rw [Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.UnitOpenShopReleaseLateJobsHardness
