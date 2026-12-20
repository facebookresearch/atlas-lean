/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.TaylorArisDispersion

/-! # Tests for Taylor–Aris dispersion in a circular tube -/

open Set

/-- Concrete dispersion value `D_eff = 49 / 48` for unit radius, diffusivity, and mean velocity
(`G = 8`, `μ = 1`, `R = 1`, `D = 1`). -/
example : ∃ χ : ℝ → ℝ,
    ContDiffOn ℝ 2 χ (Icc (0 : ℝ) 1) ∧
      (1 : ℝ) + (2 / (1 : ℝ) ^ 2) * ∫ r in (0 : ℝ)..1,
        r * ((FlowCoordinateBernoulli.pipePoiseuilleVelocity 8 1 1
          (FlowCoordinateBernoulli.crossSectionPoint 0 (r, 0)) 2 - 1) * χ r) = 49 / 48 := by
  have hU : FlowCoordinateBernoulli.pipeMeanVelocity 8 1 1 0 = 1 := by
    rw [FlowCoordinateBernoulli.pipeMeanVelocity_eq one_pos one_pos]
    norm_num
  obtain ⟨_, ⟨χ, hχ⟩, _, hall⟩ :=
    WantedExt.Chemistry.taylorAris_dispersion (μ := 1) (R := 1) (D := 1) 8 1 0
      one_pos one_pos one_pos hU
  obtain ⟨_, _, heff, _, _, _, _, _⟩ := hall χ hχ
  dsimp only at heff
  refine ⟨χ, hχ.1, ?_⟩
  rw [heff]
  norm_num

/-- Zero pressure gradient (`G = 0`, `U = 0`) leaves only molecular diffusivity `D_eff = D`. -/
example : ∃ χ : ℝ → ℝ,
    (3 : ℝ) + (2 / (2 : ℝ) ^ 2) * ∫ r in (0 : ℝ)..2,
      r * ((FlowCoordinateBernoulli.pipePoiseuilleVelocity 0 1 2
        (FlowCoordinateBernoulli.crossSectionPoint 0 (r, 0)) 2 - 0) * χ r) = 3 := by
  have hU : FlowCoordinateBernoulli.pipeMeanVelocity 0 1 2 0 = 0 := by
    rw [FlowCoordinateBernoulli.pipeMeanVelocity_eq one_pos two_pos]
    norm_num
  obtain ⟨_, ⟨χ, hχ⟩, _, hall⟩ :=
    WantedExt.Chemistry.taylorAris_dispersion (μ := 1) (R := 2) (D := 3) 0 0 0
      one_pos two_pos (by norm_num) hU
  obtain ⟨_, _, _, _, _, hzero, _, _⟩ := hall χ hχ
  dsimp only at hzero
  exact ⟨χ, hzero rfl⟩

/-- Flow reversal (`G = -8`, `U = -1`) gives the same enhancement `49 / 48`. -/
example : ∃ χ : ℝ → ℝ,
    (1 : ℝ) + (2 / (1 : ℝ) ^ 2) * ∫ r in (0 : ℝ)..1,
      r * ((FlowCoordinateBernoulli.pipePoiseuilleVelocity (-8) 1 1
        (FlowCoordinateBernoulli.crossSectionPoint 0 (r, 0)) 2 - (-1)) * χ r) = 49 / 48 := by
  have hU : FlowCoordinateBernoulli.pipeMeanVelocity (-8) 1 1 0 = -1 := by
    rw [FlowCoordinateBernoulli.pipeMeanVelocity_eq one_pos one_pos]
    norm_num
  obtain ⟨_, ⟨χ, hχ⟩, _, hall⟩ :=
    WantedExt.Chemistry.taylorAris_dispersion (μ := 1) (R := 1) (D := 1) (-8) (-1) 0
      one_pos one_pos one_pos hU
  obtain ⟨_, _, heff, _, _, _, _, _⟩ := hall χ hχ
  dsimp only at heff
  refine ⟨χ, ?_⟩
  rw [heff]
  norm_num
