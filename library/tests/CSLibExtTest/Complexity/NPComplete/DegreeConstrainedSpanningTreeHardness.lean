/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to DEGREE-CONSTRAINED SPANNING TREE
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree

-- Two unit clauses on the same variable are consistent exactly when their signs agree.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ (i : ℕ) (a b : Bool),
      degreeConstrainedSpanningTreeDec (f (encodeCNF [[(i, a)], [(i, b)]])) = true ↔ a = b) ∧
    ∀ x, decodeCNF x = none → degreeConstrainedSpanningTreeDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_degreeConstrainedSpanningTree
  refine ⟨f, hf, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  intro i a b
  rw [← h, satDec_encodeCNF]
  simp [CNFSat]
  exact ⟨fun ⟨_, ha, hb⟩ => ha.symm.trans hb, fun he => ⟨fun _ => a, rfl, he⟩⟩

open MetaMathlibExt.BitstringEncoding

-- A single vertex is allowed even though the supplied degree bound exceeds the vertex count.
example : degreeConstrainedSpanningTreeDec
    (bitEncode ((1, [], 2) : DegreeConstrainedSpanningTreeInstance)) = true := by
  simp only [degreeConstrainedSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [], .refl _, by simp, rfl,
    SimpleGraph.Connected.of_subsingleton, ?_⟩
  simp

-- In a three-leaf star every spanning tree must use all three edges at the center.
example : ¬ DegreeConstrainedSpanningTreeFeasible (4, [(1, 0), (0, 2), (3, 0)], 2) := by
  rintro ⟨T, hs, _, hl, _, hb⟩
  obtain rfl : T = [(1, 0), (0, 2), (3, 0)] := hs.eq_of_length hl
  exact hb 0 (by decide) ⟨_, .refl _, rfl, by decide⟩
