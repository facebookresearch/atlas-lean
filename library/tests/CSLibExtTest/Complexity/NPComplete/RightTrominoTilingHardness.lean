/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RightTrominoTilingHardness
import CSLibExt.Complexity.NPComplete.RightTrominoTilingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction of SAT to TILING A REGION WITH RIGHT TROMINOES

The search for a tiling runs on small regions, and the instance map on small instances of EXACT
COVER BY 3-SETS with and without an exact cover, and on malformed ones. The reduction from SAT
gives the right answer on a satisfiable formula, on an unsatisfiable formula and on a bit string
that encodes no formula.
-/

namespace CSLibExtTest.Complexity.NPComplete.RightTrominoTilingHardness

open MetaMathlibExt.Complexity.NPComplete RightTrominoTiling
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance)
open Cslib.Complexity Cslib.CookLevin

-- A `2 × 3` rectangle has a tiling. A row of three cells and the `3 × 3` square have none.
example : solve 6 [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2)] = true := by decide +kernel
example : solve 3 [(0, 0), (1, 0), (2, 0)] = false := by decide +kernel
example : solve 9 [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2), (2, 2)] =
    false := by decide +kernel

-- The tiles in a `cross` square can cover the ports to the west and to the south, but not those to
-- the west and to the east.
example : solve 17 (withPorts (inner .cross) true false true false) = true := by decide +kernel
example : solve 17 (withPorts (inner .cross) true true false false) = false := by decide +kernel

-- The only three-element subset of `{0, 1, 2}` is an exact cover, and the region has a tiling.
private def oneSet : ExactCoverBy3SetsInstance := (1, [[0, 1, 2]])

example : (reduce oneSet).length = 135 := by decide +kernel

example : RightTrominoTilingFeasible (reduce oneSet) := by
  refine ((reduce_correct oneSet).mpr ⟨by simp [oneSet, ExactCoverBy3Sets.WellFormed],
    [[0, 1, 2]], List.Sublist.refl _, fun x hx => ⟨[0, 1, 2], ?_, by simp⟩⟩).2
  change x < 3 at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, true_and]
  omega

-- Of these subsets of `{0, …, 5}`, only the first contains `1` and only the second contains `3`.
-- Both contain `2`, so there is no exact cover. The region has distinct cells and no tiling.
private def threeSets : ExactCoverBy3SetsInstance := (2, [[0, 1, 2], [2, 3, 4], [4, 5, 0]])

private theorem wellFormed_threeSets : WellFormed (reduce threeSets) :=
  (wellFormed_iff _).mpr (nodup_region _ _ _)

example : ¬ RightTrominoTilingFeasible (reduce threeSets) := by
  intro h
  obtain ⟨-, sub, hsub, hs⟩ := (reduce_correct threeSets).mp ⟨wellFormed_threeSets, h⟩
  obtain ⟨A, ⟨hA, hA₁⟩, -⟩ := hs 1 (by decide)
  obtain ⟨B, ⟨hB, hB₃⟩, -⟩ := hs 3 (by decide)
  have hA' : A = [0, 1, 2] := by
    have := hsub.subset hA
    simp only [threeSets, List.mem_cons, List.not_mem_nil, or_false] at this
    obtain rfl | rfl | rfl := this <;> simp at hA₁ ⊢
  have hB' : B = [2, 3, 4] := by
    have := hsub.subset hB
    simp only [threeSets, List.mem_cons, List.not_mem_nil, or_false] at this
    obtain rfl | rfl | rfl := this <;> simp at hB₃ ⊢
  have := (hs 2 (by decide)).unique ⟨hA, by simp [hA']⟩ ⟨hB, by simp [hB']⟩
  simp [hA', hB'] at this

-- A repeated element, an element out of range, a set with two elements and too few sets: these
-- instances are mapped to a single cell.
example : reduce (1, [[0, 1, 1]]) = [(0, 0)] := by decide +kernel
example : reduce (1, [[0, 1, 3]]) = [(0, 0)] := by decide +kernel
example : reduce (1, [[0, 1]]) = [(0, 0)] := by decide +kernel
example : reduce (2, [[0, 1, 2]]) = [(0, 0)] := by decide +kernel

-- The empty instance is mapped to the empty region.
example : reduce (0, []) = [] := by decide +kernel

example : NPComplete rightTrominoTilingDec :=
  ⟨rightTrominoTiling_mem_NP, NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_rightTrominoTiling⟩

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    rightTrominoTilingDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    rightTrominoTilingDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    rightTrominoTilingDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_rightTrominoTiling
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨a, ha⟩
    simp at ha
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.RightTrominoTilingHardness
