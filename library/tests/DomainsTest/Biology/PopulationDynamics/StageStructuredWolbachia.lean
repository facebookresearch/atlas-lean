/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.StageStructuredWolbachiaStability
import Mathlib.Tactic.NormNum

/-!
# Tests for the stage-structured Wolbachia model
-/

namespace DomainsTest.Biology.PopulationDynamics.StageStructuredWolbachia

open MathlibExt.Analysis.ODE (IsLocallyExponentiallyStable)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open Domains.Biology.PopulationDynamics.StageStructuredWolbachia

-- Illustrative rates: 10 eggs per female per day for both types, perfect maternal transmission,
-- an even sex ratio, unit hatching, emergence and egg and larval death rates, female death rates
-- 1/4 (uninfected) and 1/2 (infected), male death rates 1/4 and larval carrying capacity 100.
noncomputable def site : Parameters where
  φu := 10
  φw := 10
  vw := 1
  bf := 1 / 2
  bm := 1 / 2
  ψ := 1
  δ := 1
  μeu := 1
  μew := 1
  μl := 1
  μfu := 1 / 4
  μfw := 1 / 2
  μmu := 1 / 4
  μmw := 1 / 4
  Kl := 100
  φu_pos := by norm_num
  φw_pos := by norm_num
  vw_pos := by norm_num
  vw_le_one := by norm_num
  bf_pos := by norm_num
  bm_pos := by norm_num
  bf_add_bm := by norm_num
  ψ_pos := by norm_num
  δ_pos := by norm_num
  μeu_pos := by norm_num
  μew_pos := by norm_num
  μl_pos := by norm_num
  μfu_pos := by norm_num
  μfw_pos := by norm_num
  μmu_pos := by norm_num
  μmw_pos := by norm_num
  Kl_pos := by norm_num

-- An uninfected female leaves `(1/4) (1/2) 40 = 5` uninfected daughters per generation.
theorem G0u_site : G0u site = 5 := by
  rw [G0u_eq]
  norm_num [site]

-- An infected female leaves `(1/4) (1/2) 20 = 5/2` infected daughters per generation.
theorem G0w_site : G0w site = 5 / 2 := by
  rw [G0w_eq]
  norm_num [site]

-- With 100 infected females and nothing else, infected eggs appear at 1000 per day.
example : field site (Sum.elim ![0, 0, 100, 0] 0) (.inl 0) = 1000 := by
  rw [field_inl]
  norm_num [site]

-- Without any males the mating probability is read as `0`: uninfected females lay no eggs.
example : field site (Sum.elim 0 ![0, 0, 100, 0]) (.inr 0) = 0 := by
  rw [field_inr]
  norm_num [site]

-- At the infection-free equilibrium there are `100 (1 - 1/5) = 80` uninfected larvae.
example : infectionFreeEquilibrium site (.inr 1) = 80 := by
  rw [infectionFreeEquilibrium_inr, G0u_site]
  norm_num [site]

-- At the complete-infection equilibrium there are `100 (1 - 2/5) = 60` infected larvae.
example : completeInfectionEquilibrium site (.inl 1) = 60 := by
  rw [completeInfectionEquilibrium_inl, G0w_site]
  norm_num [site]

-- The new-infection matrix has the single entry `v_w φ_w = 10`.
example : newInfections site 0 2 = 10 := by
  rw [newInfections_eq]
  norm_num [site]

-- At the infection-free equilibrium, hatching enters the transition matrix at rate `δ / G₀ᵘ`.
example : transitions site 1 0 = -(1 / 5) := by
  rw [transitions_eq, G0u_site]
  norm_num [site]

-- The invasion number is `G₀ʷ / G₀ᵘ = 1/2`.
theorem R0_site : R0 (newInfections site) (transitions site) = 1 / 2 := by
  rw [R0_eq, G0w_site, G0u_site]
  norm_num

-- Both boundary equilibria are locally exponentially stable: the model is bistable.
example : IsLocallyExponentiallyStable (field site) (infectionFreeEquilibrium site) ∧
    IsLocallyExponentiallyStable (field site) (completeInfectionEquilibrium site) := by
  obtain ⟨-, hfree, hcomplete⟩ := (invasion_threshold_and_bistability site).2.2.2.2.2 rfl
    (by rw [R0_site]; norm_num) (by rw [G0w_site]; norm_num)
  exact ⟨hfree.2, hcomplete.2⟩

end DomainsTest.Biology.PopulationDynamics.StageStructuredWolbachia
