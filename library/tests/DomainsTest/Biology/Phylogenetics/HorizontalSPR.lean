/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.HorizontalSPRClusters
import Mathlib.Tactic.IntervalCases

open Domains.Biology.Phylogenetics.RankedSPR
open Domains.Biology.PopulationGenetics.RankedGeneTree
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace DomainsTest.RankedSPR

private def three (s : LineagePair 3) : RankedHistory 3 := fun t =>
  match t with
  | ⟨0, _⟩ => s
  | ⟨1, _⟩ => show LineagePair 2 from ⟨{0, 1}, by decide⟩

private def firstTree := three ⟨{0, 1}, by decide⟩
private def secondTree := three ⟨{0, 2}, by decide⟩

-- The old parent and the parent of the target are both the root.
private theorem exampleMove : Regraft firstTree secondTree 4 3 1 4 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  intro k z h3 h1 h2
  by_cases hk : 3 ≤ k ∧ k < 5
  · by_cases hz : z < k
    · obtain ⟨hk, hk'⟩ := hk
      interval_cases k <;> interval_cases z <;> first | omega | decide
    · exact iff_of_false (fun h => hz (bounds h).2.2) (fun h => hz (bounds h).2.2)
  · simp [children, show ¬(3 ≤ k ∧ k < 2 * 3 - 1) from hk]

example : HSPRMove firstTree secondTree :=
  (hsprMove_iff_of_edges_eq exampleMove.edges_eq).mpr
    ⟨exampleMove.top, exampleMove.stay, exampleMove.target, by decide, by decide⟩

example : (4, 2) ∈ edges firstTree :=
  ((hsprMove_iff_of_edges_eq exampleMove.edges_eq).mp ⟨_, _, _, _, _, exampleMove⟩).2.2.1

example : nodeCluster secondTree 3 = {0, 2} := by
  rw [exampleMove.at_rank (b := 0) (by decide) (by decide)]
  decide +kernel

example : nodeCluster secondTree 4 = nodeCluster firstTree 4 := by
  rw [exampleMove.above_rank (b := 0) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

end DomainsTest.RankedSPR
