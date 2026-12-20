/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ImpartialPairwiseComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for impartial pairwise comparison protocols

Smith's protocol with `λ = T̄ = 1` on two strategies:

* its rates are admissible, `min (1/2) 1 = 1/2` and `min 2 1 = 1`;
* the potential is `∫₀¹ min s 1 ds = 1/2` at `1`;
* it is Nash stationary and `δ`-passive and satisfies (10d);
* at `p = (0, ν)` the dissipation function is `min ν 1 · ψ(ν)` at `x = (1, 0)` and `0` at
  `x = (0, 1)`, with `ψ(ν) ≥ ν - 1`, so it is not Lipschitz on `𝕏 × ℝ²`: the Lipschitz condition
  of the source's Assumption 2 fails for these functions.
-/

namespace MathlibExtTest.GameTheory.ImpartialPairwiseComparison

open Set
open MathlibExt.Analysis.Convex.ConstrainedOptimization
open MathlibExt.GameTheory.EvolutionaryDynamicsModel
open MathlibExt.GameTheory.ImpartialPairwiseComparison

-- Smith's rates with `λ = T̄ = 1`.
noncomputable abbrev φS : Fin 2 → ℝ → ℝ := fun _ => smithRate 1 1

theorem hφS : IsIPCRates φS 1 := isIPCRates_smith one_pos one_pos

example : smithRate 1 1 (1 / 2) = 1 / 2 ∧ smithRate 1 1 2 = 1 := by
  norm_num [smithRate]

/-- The potential of Smith's rate at `1` is `∫₀¹ min s 1 ds = 1/2`. -/
example (j : Fin 2) : ipcPotential φS j 1 = 1 / 2 := by
  rw [ipcPotential, intervalIntegral.integral_congr (g := fun s => s) fun s hs => ?_,
    integral_id]
  · norm_num
  · rw [uIcc_of_le zero_le_one] at hs
    simp only [φS, smithRate, one_mul, max_eq_left hs.1, min_eq_left hs.2]

/-- Smith's protocol is Nash stationary and `δ`-passive, and satisfies (10d). -/
example : IsNashStationary (ipcProtocol φS) ∧
    IsDeltaPassive (ipcProtocol φS) (ipcStorage φS) (ipcDissipation φS) ∧
    ∀ y ∈ simplex 2, ∀ p, ∀ α : ℝ, 1 ≤ α →
      ipcDissipation φS (y, p) ≤ ipcDissipation φS (y, α • p) :=
  (ipcProtocol_conditions hφS).2

-- `ψ(ν) ≥ ν - 1` for `ν ≥ 1`.
theorem sub_one_le_potential (j : Fin 2) {ν : ℝ} (hν : 1 ≤ ν) : ν - 1 ≤ ipcPotential φS j ν := by
  have hc := hφS.continuous_rate j
  have e : ipcPotential φS j ν - ipcPotential φS j 1 = ∫ s in (1 : ℝ)..ν, φS j (max s 0) :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have e2 : ∫ s in (1 : ℝ)..ν, φS j (max s 0) = ∫ _s in (1 : ℝ)..ν, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hν] at hs
    simp only [φS, smithRate, one_mul, max_eq_left (by linarith [hs.1] : (0 : ℝ) ≤ s)]
    exact min_eq_right hs.1
  rw [e2, intervalIntegral.integral_const, smul_eq_mul, mul_one] at e
  linarith [ipcPotential_nonneg hφS j 1]

theorem rate_zero : smithRate 1 1 0 = 0 := by norm_num [smithRate]

theorem potential_zero (j : Fin 2) {d : ℝ} (hd : d ≤ 0) : ipcPotential φS j d = 0 :=
  ipcPotential_eq_zero hφS hd

-- At `x = (1, 0)` and `p = (0, ν)` the dissipation function is `min ν 1 · ψ(ν)`.
theorem dissipation_left {ν : ℝ} (hν : 0 < ν) :
    ipcDissipation φS (![1, 0], ![0, ν]) = smithRate 1 1 ν * ipcPotential φS 1 ν := by
  rw [ipcDissipation_eq]
  simp [Fin.sum_univ_two, rate_zero, potential_zero _ le_rfl,
    potential_zero 0 (by linarith : -ν ≤ 0), max_eq_left hν.le]

-- At `x = (0, 1)` and `p = (0, ν)` the dissipation function vanishes.
theorem dissipation_right {ν : ℝ} (hν : 0 < ν) : ipcDissipation φS (![0, 1], ![0, ν]) = 0 := by
  rw [ipcDissipation_eq]
  simp [Fin.sum_univ_two, rate_zero, max_eq_right (by linarith : -ν ≤ 0)]

/-- The dissipation function of Smith's protocol is not Lipschitz on `𝕏 × ℝ²`. -/
example : ¬ ∃ K, LipschitzOnWith K (ipcDissipation φS) (simplex 2 ×ˢ univ) := by
  rintro ⟨K, hK⟩
  set ν : ℝ := K + 2 with hνdef
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hν : 1 ≤ ν := by linarith
  have hx1 : ![(1 : ℝ), 0] ∈ simplex 2 :=
    ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have hx2 : ![(0 : ℝ), 1] ∈ simplex 2 :=
    ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have h1 := hK.dist_le_mul (![1, 0], ![0, ν]) ⟨hx1, mem_univ _⟩ (![0, 1], ![0, ν])
    ⟨hx2, mem_univ _⟩
  have hd : dist (![(1 : ℝ), 0], ![0, ν]) (![0, 1], ![0, ν]) ≤ 1 := by
    rw [Prod.dist_eq, dist_self]
    refine max_le ((dist_pi_le_iff zero_le_one).2 fun i => ?_) zero_le_one
    fin_cases i <;> norm_num [Real.dist_eq]
  have hφν : smithRate 1 1 ν = 1 := by
    rw [smithRate, one_mul]
    exact min_eq_right hν
  rw [dissipation_left (by linarith), dissipation_right (by linarith), Real.dist_eq, sub_zero,
    hφν, one_mul] at h1
  have h2 := sub_one_le_potential 1 hν
  have h3 : |ipcPotential φS 1 ν| ≤ K := h1.trans (by nlinarith)
  rw [abs_of_nonneg (ipcPotential_nonneg hφS 1 ν)] at h3
  linarith

end MathlibExtTest.GameTheory.ImpartialPairwiseComparison
