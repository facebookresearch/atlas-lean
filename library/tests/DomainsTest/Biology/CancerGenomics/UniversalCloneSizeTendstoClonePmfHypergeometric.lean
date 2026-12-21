/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoClonePmfHypergeometric
import DomainsTest.Biology.CancerGenomics.UniversalCloneSize

/-! # The hypergeometric limit law for exponentially growing wild types -/

open Real Filter Topology
open Domains.Biology.CancerGenomics.UniversalCloneSize
open DomainsTest.Biology.CancerGenomics.UniversalCloneSize
open WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted

-- Without deaths, the masses at zero, one and two tend to 0, 1/2 and 1/6.
example : Tendsto (fun t => clonePmf (expGrowth 1) 0 t 0) atTop (𝓝 0) ∧
    Tendsto (fun t => clonePmf (expGrowth 1) 0 t 1) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => clonePmf (expGrowth 1) 0 t 2) atTop (𝓝 (1 / 6)) := by
  obtain ⟨hz, hp⟩ := tendsto_clonePmf_hypergeometric (isGrowthFunction_expGrowth zero_le_one)
    (tendsto_log_expGrowth 1) one_pos (le_refl 0) zero_lt_one
  refine ⟨?_, ?_, ?_⟩
  · simpa using hz
  · simpa [one_add_one_eq_two] using hp 1 le_rfl
  · have h := hp 2 (by decide)
    norm_num [ascPochhammer_succ_eval] at h
    exact h

-- At death rate 1/2 and growth exponent 1, γ = 2 and the singleton prefactor is 1/3.
example : Tendsto (fun t => clonePmf (expGrowth 1) (1 / 2) t 1) atTop
    (𝓝 (1 / 3 * ordinaryHypergeometric (1 : ℝ) 2 4 (1 / 2 : ℝ))) := by
  have h := (tendsto_clonePmf_hypergeometric (isGrowthFunction_expGrowth zero_le_one)
    (tendsto_log_expGrowth 1) one_pos (β := 1 / 2) (by norm_num) (by norm_num)).2 1 le_rfl
  norm_num at h
  exact h
