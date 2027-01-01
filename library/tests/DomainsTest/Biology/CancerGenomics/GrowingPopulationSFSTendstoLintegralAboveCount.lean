/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GrowingPopulationSFSTendstoLintegralAboveCount

/-!
# Tests for the population site frequency spectrum

Values of the limit `ν / ((b - d) x)` of the expected number of mutations carried by more than a
fraction `x` of the cells, given persistence: with and without deaths, and at two fractions.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.CancerGenomics.GrowingPopulationSFS
open WantedExt.Biology.CancerGenomics.GrowingPopulationSFSWanted

namespace DomainsTest.Biology.CancerGenomics.GrowingPopulationSFSTendstoLintegralAboveCount

-- Pure birth, with divisions and mutations at rate one: in the limit, two mutations are expected
-- in more than half of the cells.
example : Tendsto (fun t ↦ ∫⁻ ω, aboveCount 1 1 0 1 t (1 / 2) ω
    ∂(mutationNoiseLaw[|Prod.fst ⁻¹' Persists 1 1 0])) atTop (𝓝 2) := by
  have h := tendsto_lintegral_aboveCount (b := 1) (d := 0) (ν := 1) (x := 1 / 2)
    le_rfl one_pos one_pos (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

-- Only the net growth rate `b - d` matters: at rates two and one the limit is still two, not the
-- value `ν / (b x) = 1`.
example : Tendsto (fun t ↦ ∫⁻ ω, aboveCount 1 2 1 1 t (1 / 2) ω
    ∂(mutationNoiseLaw[|Prod.fst ⁻¹' Persists 1 2 1])) atTop (𝓝 2) := by
  have h := tendsto_lintegral_aboveCount (b := 2) (d := 1) (ν := 1) (x := 1 / 2)
    zero_le_one one_lt_two one_pos (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

-- Mutations at rate three and a quarter of the cells: `3 / ((3 - 1) / 4) = 6`.
example : Tendsto (fun t ↦ ∫⁻ ω, aboveCount 1 3 1 3 t (1 / 4) ω
    ∂(mutationNoiseLaw[|Prod.fst ⁻¹' Persists 1 3 1])) atTop (𝓝 6) := by
  have h := tendsto_lintegral_aboveCount (b := 3) (d := 1) (ν := 3) (x := 1 / 4)
    zero_le_one (by norm_num) three_pos (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end DomainsTest.Biology.CancerGenomics.GrowingPopulationSFSTendstoLintegralAboveCount
