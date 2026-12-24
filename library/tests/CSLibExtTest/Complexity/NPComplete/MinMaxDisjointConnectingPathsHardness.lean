/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinMaxDisjointConnectingPathsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to MINIMUM MAXIMUM DISJOINT CONNECTING PATHS

The reduction makes MINIMUM MAXIMUM DISJOINT CONNECTING PATHS NP-hard. The four-cycle
`2 - 0 - 3 - 1 - 2` with edges of length `0` and the bound `1` is accepted, with the two paths
`2, 0, 3` and `2, 1, 3`; it is the ladder that the reduction's PARTITION stage builds from the
empty list. The instance without vertices is rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinMaxDisjointConnectingPathsHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    minMaxDisjointConnectingPathsDec :=
  satDec_polyManyOneRed_minMaxDisjointConnectingPaths

-- With SAT NP-hard, MINIMUM MAXIMUM DISJOINT CONNECTING PATHS is NP-hard.
example : Cslib.Complexity.NPHard minMaxDisjointConnectingPathsDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    (fun A hA => Cslib.Complexity.CookLevin.Hardness.satDec_npHard A hA)
    satDec_polyManyOneRed_minMaxDisjointConnectingPaths

-- The four-cycle `2 - 0 - 3 - 1 - 2` with edges of length `0` and the bound `1`.
private abbrev cycle : MinMaxDisjointConnectingPathsInstance :=
  (4, [(0, 2, 0), (1, 2, 0), (0, 3, 0), (1, 3, 0)], 2, 3, 1)

-- The PARTITION stage of the reduction builds the four-cycle from the empty list.
example : reduce [] = cycle := by decide

private theorem cycle_adj (u v : Fin 4) (h : u ≠ v)
    (huv : ((u : ℕ), (v : ℕ)) ∈ [(0, 2), (1, 2), (0, 3), (1, 3)] ∨
      ((v : ℕ), (u : ℕ)) ∈ [(0, 2), (1, 2), (0, 3), (1, 3)]) :
    (Graph cycle).Adj u v := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  exact ⟨h, by simpa using huv⟩

-- The paths `2, 0, 3` and `2, 1, 3`.
private def cyclePath₀ : (Graph cycle).Walk ⟨2, by decide⟩ ⟨3, by decide⟩ :=
  .cons (cycle_adj 2 0 (by decide) (by simp)) (.cons (cycle_adj 0 3 (by decide) (by simp)) .nil)

private def cyclePath₁ : (Graph cycle).Walk ⟨2, by decide⟩ ⟨3, by decide⟩ :=
  .cons (cycle_adj 2 1 (by decide) (by simp)) (.cons (cycle_adj 1 3 (by decide) (by simp)) .nil)

private def cyclePaths (j : Fin 2) : (Graph cycle).Path ⟨2, by decide⟩ ⟨3, by decide⟩ :=
  if j = 0 then ⟨cyclePath₀, (SimpleGraph.Walk.isPath_def _).2 (by decide)⟩
  else ⟨cyclePath₁, (SimpleGraph.Walk.isPath_def _).2 (by decide)⟩

example : minMaxDisjointConnectingPathsDec (bitEncode cycle) = true := by
  simp only [minMaxDisjointConnectingPathsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, by decide, by decide, cyclePaths, ?_, ?_, ?_⟩
  · intro j j' h
    fin_cases j <;> fin_cases j' <;> first | rfl | simp [cyclePaths, cyclePath₀, cyclePath₁] at h
  · intro j j' hjj' v hv hv'
    fin_cases j <;> fin_cases j' <;> fin_cases v <;>
      simp_all [cyclePaths, cyclePath₀, cyclePath₁]
  · intro j
    fin_cases j <;> decide

-- The instance without vertices is rejected.
example : minMaxDisjointConnectingPathsDec
    (bitEncode ((0, [], 0, 0, 0) : MinMaxDisjointConnectingPathsInstance)) = false := by
  simp [minMaxDisjointConnectingPathsDec, bitDecode_bitEncode, WellFormed]

end CSLibExtTest.Complexity.NPComplete.MinMaxDisjointConnectingPathsHardness
