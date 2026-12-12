/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.MinorBranchSets
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.FinCases

open MetaMathlibExt SimpleGraph

private abbrev square : FinGraph := ⟨Fin 4, cycleGraph 4⟩

private def triangleBranches (i : Fin 3) : Finset (Fin 4) :=
  if i = 0 then {0, 1} else if i = 1 then {2} else {3}

-- A triangle in a square really needs a contraction: the first branch spans an edge.
example : IsMinor (cliqueFinGraph 3) square := by
  apply (isMinor_iff_exists_branchSetModel _ _).mpr
  refine ⟨fun i ↦ (triangleBranches i : Set (Fin 4)), ⟨?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i <;> simp [triangleBranches]
    · have hpair : (↑({0, 1} : Finset (Fin 4)) : Set (Fin 4)) = {0, 1} := by ext; simp
      exact (congrArg (fun s ↦ ((cycleGraph 4).induce s).Connected) hpair).mpr
        (induce_pair_connected_of_adj (show (cycleGraph 4).Adj 0 1 by decide))
    · exact Connected.of_subsingleton
    · exact Connected.of_subsingleton
  · intro i j hij
    rw [Set.disjoint_left]
    decide +revert
  · change ∀ {i j : Fin 3}, (cliqueFinGraph 3).G.Adj i j →
      ∃ x ∈ triangleBranches i, ∃ y ∈ triangleBranches j, (cycleGraph 4).Adj x y
    decide

-- A model may leave a vertex unused and ignore edges between nonadjacent pattern vertices.
example : IsMinor ⟨Fin 2, ⊥⟩ (cliqueFinGraph 3) := by
  apply (isMinor_iff_exists_branchSetModel _ _).mpr
  refine ⟨fun i : Fin 2 ↦ {i.castSucc}, ⟨fun _ ↦ Connected.of_subsingleton, ?_, ?_⟩⟩
  · exact fun _ _ hij ↦ Set.disjoint_singleton.mpr (Fin.castSucc_injective _ |>.ne hij)
  · exact fun {_ _} hij ↦ hij.elim

-- An empty pattern requires no branch sets, also in a nonempty host.
example (G : FinGraph) : IsMinor (cliqueFinGraph 0) G := by
  apply (isMinor_iff_exists_branchSetModel _ _).mpr
  exact ⟨fun i ↦ i.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩⟩

-- The forward implication returns witnesses in the host, not merely a vertex count.
example {G : FinGraph} (h : IsMinor (cliqueFinGraph 2) G) : ∃ x y, G.G.Adj x y := by
  obtain ⟨B, hB⟩ := (isMinor_iff_exists_branchSetModel _ _).mp h
  obtain ⟨x, _, y, _, hxy⟩ := hB.edge (show (cliqueFinGraph 2).G.Adj 0 1 by decide)
  exact ⟨x, y, hxy⟩
