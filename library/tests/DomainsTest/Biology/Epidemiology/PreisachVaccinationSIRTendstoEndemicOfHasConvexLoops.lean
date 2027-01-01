/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PreisachVaccinationSIRTendstoEndemicOfHasConvexLoops

/-! # Consequences of convergence for narrow Preisach loops -/

open Filter
open scoped Topology
open Domains.Biology.Epidemiology.PreisachVaccinationSIR
open WantedExt.Biology.Epidemiology.PreisachVaccinationSIRWanted

example : ∃ L > 0, ∀ P : Params, P.β = 4 → P.γ = 1 → P.μ = 1 → P.vNat = 0 →
    P.qMax = 1 → HasConvexLoops P.q → loopWidth P.q < L →
    ∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S →
      ∃ x νe, IsEndemicEquilibrium P x νe ∧ Tendsto I atTop (𝓝 x) ∧
        Tendsto S atTop (𝓝 (1 / 2)) := by
  obtain ⟨L, hpos, hconv⟩ := tendsto_endemic_of_hasConvexLoops
  refine ⟨L 4 1 1 0 1, hpos 4 1 1 0 1 (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num), ?_⟩
  intro P hβ hγ hμ hv hM hloops hwidth ν I S hsol
  have hR : 1 < P.R0 := by norm_num [Params.R0, Params.δ, hβ, hγ, hμ, hv]
  have h := (hconv P hR hloops (by simpa only [hβ, hγ, hμ, hv, hM] using hwidth)).2 ν I S hsol
  have hS : P.δ / P.β = 1 / 2 := by norm_num [Params.δ, hβ, hγ, hμ]
  simpa only [hS] using h

example (P : Params) (hR : 1 < P.R0) (hloops : HasConvexLoops P.q) :
    ∃ L > 0, loopWidth P.q < L →
      ∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S →
        (∀ t, 0 ≤ t → I (t + 1) = I t ∧ S (t + 1) = S t) →
        ∃ νe, IsEndemicEquilibrium P (I 0) νe ∧
          ∀ t, 0 ≤ t → I t = I 0 ∧ S t = P.δ / P.β := by
  obtain ⟨L, hpos, hconv⟩ := tendsto_endemic_of_hasConvexLoops
  have hα : ((0 : ℝ), (1 / 2 : ℝ)) ∈ plane := by norm_num [plane]
  have hM := (P.q_pos _ hα).trans_le (P.q_le _ hα)
  refine ⟨_, hpos P.β P.γ P.μ P.vNat P.qMax P.β_pos P.γ_pos P.μ_pos P.vNat_nonneg hM, ?_⟩
  intro hwidth ν I S hsol hperiod
  have h := hconv P hR hloops hwidth
  have hconst := h.1 ν I S hsol 1 zero_lt_one hperiod
  obtain ⟨x, νe, heq, hI, hS⟩ := h.2 ν I S hsol
  have hI₀ : Tendsto I atTop (𝓝 (I 0)) := tendsto_const_nhds.congr' <|
    (eventually_ge_atTop 0).mono fun t ht => (hconst t ht).1.symm
  have hS₀ : Tendsto S atTop (𝓝 (S 0)) := tendsto_const_nhds.congr' <|
    (eventually_ge_atTop 0).mono fun t ht => (hconst t ht).2.symm
  have hIx : I 0 = x := tendsto_nhds_unique hI₀ hI
  have hSδ : S 0 = P.δ / P.β := tendsto_nhds_unique hS₀ hS
  exact ⟨νe, hIx ▸ heq, fun t ht => ⟨(hconst t ht).1, (hconst t ht).2.trans hSδ⟩⟩
