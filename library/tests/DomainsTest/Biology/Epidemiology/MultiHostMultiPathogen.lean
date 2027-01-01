/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MultiHostMultiPathogenBranching
import Mathlib.Tactic.NormNum

/-!
# Tests for the multi-host, multi-pathogen transmission model
-/

namespace DomainsTest.Biology.Epidemiology.MultiHostMultiPathogen

open MeasureTheory
open MathlibExt.Probability.MultitypeGaltonWatson (genFun extinctionProb offspringSum)
open Domains.Biology.Epidemiology.MultiHostMultiPathogen

-- Illustrative rates for two host species and one pathogen: birth rates 1 and 2, death rates
-- 1/10 and 1/5 (so 10 susceptible hosts of each species at the disease-free equilibrium), all
-- transmission rates 1/100, latency exit rate 1/2 and recovery rate 1/4.
noncomputable def site : Parameters 2 1 where
  b := ![1, 2]
  d := ![1 / 10, 1 / 5]
  β := fun _ _ _ => 1 / 100
  ε := fun _ _ => 1 / 2
  γ := fun _ _ => 1 / 4
  b_pos := by intro p; fin_cases p <;> norm_num
  d_pos := by intro p; fin_cases p <;> norm_num
  β_nonneg := by intro _ _ _; norm_num
  ε_pos := by intro _ _; norm_num
  γ_nonneg := by intro _ _; norm_num

-- Ten susceptible hosts of the first species at the disease-free equilibrium.
example : diseaseFreeEquilibrium site (.inr (0, 0)) = 10 := by
  rw [diseaseFreeEquilibrium_susceptible]
  norm_num [site]

-- The disease-free equilibrium is an equilibrium.
example : field site (diseaseFreeEquilibrium site) = 0 :=
  (threshold_at_diseaseFreeEquilibrium site).1

-- Latent hosts of the first species leave the latent class at rate 1/2 + 1/10.
example : field site (Sum.elim (fun _ => 1) 0) (.inl ((0, 0), 0)) = -(3 / 5) := by
  rw [field_latent]
  norm_num [site]

-- A latent host with an infectious child of probability generating value 1/2 at its own type
-- has generating function (1/2 · 1/2 + 1/10) / (1/2 + 1/10) = 7/12.
example : genFun (offspringLaw site) (fun _ => 1 / 2) ((0, 0), 0) = 7 / 12 := by
  rw [genFun_offspringLaw_latent]
  norm_num [site]

-- The offspring law of each type is a probability measure.
example : IsProbabilityMeasure (offspringLaw site ((1, 1), 0)) := inferInstance

-- From an empty initial population the process dies out.
example : ⨆ k, ((fun μ => μ.bind (offspringSum (offspringLaw site)))^[k]
    (Measure.dirac 0)).real {0} = 1 := by
  rw [(extinction_probabilities_of_branching_approximation site).2.2.2.1]
  simp

-- Every type has a positive extinction probability.
example : 0 < extinctionProb (offspringLaw site) ((1, 0), 0) :=
  (extinction_probabilities_of_branching_approximation site).2.2.2.2.2.1 _

end DomainsTest.Biology.Epidemiology.MultiHostMultiPathogen
