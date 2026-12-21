/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.MaderCliqueMinor
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.NormNum

open SimpleGraph MetaMathlibExt
open MathlibExt.Combinatorics.MatchingCutGirthWanted (avgDegree)

-- One edge on four vertices has average degree 1/2, exactly the r = 1 threshold.
example : IsMinor (cliqueFinGraph 1) ⟨Fin 4, edge 0 1⟩ := by
  apply mader_cliqueMinor_of_averageDegree
  norm_num [avgDegree, edgeFinset_card, Set.fintypeCard_eq_ncard,
    edgeSet_edge_of_ne (by decide : (0 : Fin 4) ≠ 1)]

-- A four-cycle meets the r = 3 threshold with equality, but has no triangle subgraph.
example : IsMinor (cliqueFinGraph 3) ⟨Fin 4, cycleGraph 4⟩ := by
  apply mader_cliqueMinor_of_averageDegree
  have he : (cycleGraph 4).edgeFinset.card = 4 := by decide
  norm_num [avgDegree, he]
