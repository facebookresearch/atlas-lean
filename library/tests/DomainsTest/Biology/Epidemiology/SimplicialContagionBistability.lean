/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SimplicialContagionBistability

open Domains.Biology.Epidemiology.SimplicialContagionBistability Real Set
open MathlibExt.Dynamics.EquilibriumStability

private lemma sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

-- For triangle infectivity `4` the critical edge infectivity is `2 * 2 - 4 = 0`.
example : criticalInfectivity 4 = 0 := by
  rw [criticalInfectivity_def, sqrt_four]
  norm_num

-- At the critical point the two roots meet at the positive density `1 / 2`.
example : rootPlus (criticalInfectivity 4) 4 = 1 / 2 ∧
    rootMinus (criticalInfectivity 4) 4 = 1 / 2 := by
  obtain ⟨-, hp, hm, -⟩ := rootPlus_criticalInfectivity (lamΔ := 4) (by norm_num)
  have hc : criticalInfectivity 4 = 0 := by
    rw [criticalInfectivity_def, sqrt_four]
    norm_num
  rw [hp, hm, hc]
  norm_num

-- For `λ = 1/2` between `λ_c = 0` and `1` the model is bistable: `0` attracts the solutions
-- starting below the critical mass `ρ⁻`, and `ρ⁺ < 1` attracts those above it.
example : 0 < rootMinus (1 / 2) 4 ∧ rootPlus (1 / 2) 4 < 1 ∧
    IsGloballyAttracting
      (fun x => IsIntegralCurveOn x (fun _ => drift (1 / 2) 4) (Ici 0)) 0
      (Ico 0 (rootMinus (1 / 2) 4)) := by
  have hc : criticalInfectivity 4 < 1 / 2 := by
    rw [criticalInfectivity_def, sqrt_four]
    norm_num
  obtain ⟨hm, -, hp, -, -, -, -, h0, -⟩ :=
    phase_bistable (lam := 1 / 2) (lamΔ := 4) (by norm_num) (by norm_num) hc (by norm_num)
  exact ⟨hm, hp, h0⟩

-- For `λ = 2` and `λ_Δ = 1` the endemic root is `(√5 - 1) / 2`, and it attracts `(0, 1]`.
example : rootPlus 2 1 = (√5 - 1) / 2 ∧
    IsGloballyAttracting (fun x => IsIntegralCurveOn x (fun _ => drift 2 1) (Ici 0))
      ((√5 - 1) / 2) (Ioc 0 1) := by
  have hr : rootPlus 2 1 = (√5 - 1) / 2 := by
    rw [rootPlus_def, discriminant_def]
    norm_num
    ring
  obtain ⟨-, -, -, -, -, -, -, hatt⟩ := phase_of_one_lt (lam := 2) (lamΔ := 1) (by norm_num)
    (by norm_num)
  exact ⟨hr, hr ▸ hatt⟩

-- With weak triangle infectivity, below the edge threshold `0` is the only steady state in
-- `[0, 1]`.
example (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) : drift (1 / 2) (1 / 2) ρ = 0 ↔ ρ = 0 :=
  (phase_of_lt_one_of_le_one (lam := 1 / 2) (lamΔ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 ρ hρ
