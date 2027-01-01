/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.DepthCharacterization

/-! # Tests for the depth characterization of anomaly-producing species trees -/

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open WantedExt.Biology.DepthCharacterizationWanted

-- A permuted balanced quartet has depth two, even when the unused root length is negative.
example : ¬ ProducesAnomalies (.node (.node (.leaf 3) (.leaf 1) 2)
    (.node (.leaf 0) (.leaf 2) 1) (-1) : SpeciesTree 4) := by
  apply mt (producesAnomalies_iff_depth_ge_three 4 _ (by unfold WellFormed; decide +kernel)).1.mp
  decide

-- At depth three, one of the four lineages can itself represent a cherry. The input lengths
-- need not already be in the anomaly zone: the claim concerns the topology.
example : ProducesAnomalies (.node (.node (.leaf 4) (.leaf 0) 0)
    (.node (.leaf 2) (.node (.leaf 3) (.leaf 1) 0) 0) 0 : SpeciesTree 5) := by
  apply (producesAnomalies_iff_depth_ge_three 5 _ (by unfold WellFormed; decide +kernel)).1.mpr
  decide

-- A single species has no pair of consecutive internal branches.
example : ¬ ProducesAnomalies (.leaf 0 : SpeciesTree 1) := by
  apply mt (producesAnomalies_iff_depth_ge_three 1 _ (by unfold WellFormed; decide +kernel)).2.mp
  exact id
