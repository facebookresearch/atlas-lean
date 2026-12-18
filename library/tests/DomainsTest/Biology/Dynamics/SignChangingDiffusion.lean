/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.SignChangingDiffusion
import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

open Filter Topology Set

namespace DomainsTest.Biology.Dynamics.SignChangingDiffusion

open WantedExt.Biology.SignChangingDiffusionWanted

/-! ### The instance `Di = 5`, `Dg = 1`, `lambda = 1`: the diffusivity changes sign -/

example : diffusivity 5 1 0 = 5 := by norm_num [diffusivity]

example : diffusivity 5 1 1 = 1 := by norm_num [diffusivity]

/-- Backward diffusion at `u = 2 / 3`, inside `(α, β)`. -/
example : diffusivity 5 1 (2 / 3) < 0 := by norm_num [diffusivity]

example : reaction 1 (1 / 2) = 1 / 4 := by norm_num [reaction]

/-! ### The minimal speed `c = 2 √(lambda Di)` -/

example : ∃ u : ℝ → ℝ, IsSmoothWaveProfile 5 1 1 (2 * √(1 * 5)) u ∧ Antitone u ∧
    (∀ z, 0 ≤ u z) ∧ Tendsto u atBot (𝓝 1) ∧ Tendsto u atTop (𝓝 0) :=
  exists_smooth_monotone_wave 5 1 1 _ one_pos one_pos (by norm_num) le_rfl

/-! ### A supercritical speed, conjunct by conjunct -/

private lemma speed_six : 2 * √((1 : ℝ) * 5) ≤ 6 := by
  have : √((1 : ℝ) * 5) ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

/-- The profile is `C¹`. -/
example : ∃ u : ℝ → ℝ, Continuous (deriv u) ∧ Tendsto u atTop (𝓝 0) := by
  obtain ⟨u, hu, -, -, -, h0⟩ :=
    exists_smooth_monotone_wave 5 1 1 6 one_pos one_pos (by norm_num) speed_six
  have hC : ContDiff ℝ 1 u := hu.1
  exact ⟨u, hC.continuous_deriv le_rfl, h0⟩

/-- The flux equation `(D(u) u')' = -c u' - lambda u (1 - u)` holds at every point. -/
example : ∃ u : ℝ → ℝ, ∀ z, deriv (fun y => diffusivity 5 1 (u y) * deriv u y) z =
    -6 * deriv u z - reaction 1 (u z) := by
  obtain ⟨u, ⟨-, hflux⟩, -⟩ :=
    exists_smooth_monotone_wave 5 1 1 6 one_pos one_pos (by norm_num) speed_six
  exact ⟨u, fun z => (hflux z).deriv⟩

/-- The profile is nonincreasing with values in `[0, 1]`. -/
example : ∃ u : ℝ → ℝ, ∀ z, 0 ≤ u z ∧ u z ≤ 1 ∧ u (z + 1) ≤ u z := by
  obtain ⟨u, -, hanti, hnn, h1, -⟩ :=
    exists_smooth_monotone_wave 5 1 1 6 one_pos one_pos (by norm_num) speed_six
  exact ⟨u, fun z => ⟨hnn z, hanti.ge_of_tendsto h1 z, hanti (by linarith)⟩⟩

/-- The smooth wave crosses the backward-diffusion region `D(u) < 0`. -/
example : ∃ u : ℝ → ℝ, IsSmoothWaveProfile 5 1 1 6 u ∧ ∃ z, diffusivity 5 1 (u z) < 0 := by
  obtain ⟨u, hu, -, -, h1, h0⟩ :=
    exists_smooth_monotone_wave 5 1 1 6 one_pos one_pos (by norm_num) speed_six
  obtain ⟨a, ha⟩ := (h1.eventually (lt_mem_nhds (show (2 : ℝ) / 3 < 1 by norm_num))).exists
  obtain ⟨b, hb⟩ := (h0.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / 3 by norm_num))).exists
  have hC : ContDiff ℝ 1 u := hu.1
  obtain ⟨z, hz⟩ := intermediate_value_univ b a hC.continuous ⟨hb.le, ha.le⟩
  exact ⟨u, hu, z, by rw [hz]; norm_num [diffusivity]⟩

end DomainsTest.Biology.Dynamics.SignChangingDiffusion
