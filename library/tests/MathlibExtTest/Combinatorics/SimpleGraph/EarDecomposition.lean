/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.EarDecomposition
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

open SimpleGraph

-- With all vertices already present, a missing chord still forms a one-edge ear.
private abbrev square : (⊤ : SimpleGraph (Fin 4)).Subgraph := toSubgraph (cycleGraph 4) le_top

example (h : (⊤ : SimpleGraph (Fin 4)).Adj 0 2) : square.IsOpenEar h.toWalk := by
  refine ⟨h.isPath_toWalk, h.ne, Set.mem_univ _, Set.mem_univ _, ?_, fun _ ↦ ?_⟩
  · intro x hx _
    simpa [h.support_toWalk] using hx
  · change ¬(cycleGraph 4).Adj 0 2
    decide

example (h : (⊤ : SimpleGraph (Fin 4)).Adj 0 1) : ¬square.IsOpenEar h.toWalk :=
  fun he ↦ he.new_edge h.length_toWalk (show (cycleGraph 4).Adj 0 1 by decide)

-- The triangle meets the order threshold; a single edge does not.
example : (⊤ : (cycleGraph 3).Subgraph).HasOpenEarDecomposition := by
  apply (isVertexConnected_two_iff_hasOpenEarDecomposition _).mp
  rw [isVertexConnected_two_iff]
  decide

example : ¬(⊤ : (completeGraph (Fin 2)).Subgraph).HasOpenEarDecomposition := by
  intro he
  have h := ((isVertexConnected_two_iff_hasOpenEarDecomposition _).mpr he).card_gt
  simp at h
