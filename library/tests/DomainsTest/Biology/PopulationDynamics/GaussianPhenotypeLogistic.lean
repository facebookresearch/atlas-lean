/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.GaussianPhenotypeLogistic
import Mathlib.Tactic.NormNum

/-! # Endpoint derivatives and limits of integrals -/

open Filter MeasureTheory Set WantedExt.Biology.GaussianPhenotypeLogisticWanted
open scoped Topology

-- At the threshold, the derivative assertions still apply at the closed endpoint.
example : ∃ (n : ℝ → ℝ → ℝ) (v m ρ : ℝ → ℝ),
    derivWithin v (Ici 0) 0 = 0 ∧ derivWithin m (Ici 0) 0 = -2 ∧
    derivWithin ρ (Ici 0) 0 = -21 ∧
    derivWithin (fun t ↦ n t 0) (Ici 0) 0 = iteratedDeriv 2 (n 0) 0 + n 0 0 * (-5) := by
  obtain ⟨n, v, m, ρ, _, hv, hm, hρ, _, heq, hd, _⟩ :=
    exists_gaussian_solution 1 1 2 0 3 1 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨dv, dm, dρ⟩ := hd 0 le_rfl
  have dn := (heq 0 le_rfl 0).2.2
  have hu := uniqueDiffWithinAt_Ici (0 : ℝ)
  refine ⟨n, v, m, ρ, ?_⟩
  rw [dv.derivWithin hu, dm.derivWithin hu, dρ.derivWithin hu, dn.derivWithin hu]
  norm_num [hv, hm, hρ]

-- Above the threshold, transfer the scalar limit to the spatial integrals.
example : ∃ n : ℝ → ℝ → ℝ, (∀ t ≥ 0, Integrable (n t)) ∧ (∫ y, n 0 y) = 2 ∧
    Tendsto (fun t ↦ ∫ y, n t y) atTop (𝓝 1) := by
  obtain ⟨n, _, _, ρ, _, _, _, hρ, hs, _, _, _, _, hlim⟩ :=
    exists_gaussian_solution 4 5 3 1 2 1 (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨n, fun t ht ↦ (hs t ht).2.1, (hs 0 le_rfl).2.2.2.symm.trans hρ, ?_⟩
  have hl : Tendsto ρ atTop (𝓝 1) := by
    have h : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [h, show ((5 : ℝ) - 2) / 3 = 1 by norm_num] using hlim (by rw [h]; norm_num)
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (hs t ht).2.2.2
