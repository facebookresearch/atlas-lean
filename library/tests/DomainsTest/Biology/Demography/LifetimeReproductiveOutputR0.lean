/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Demography.LifetimeReproductiveOutputR0
import DomainsTest.Biology.Demography.LifetimeReproductiveOutputStatistics
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the mean lifetime reproductive output of a newborn and `R₀`

* `lifetime_reproductive_output_R0` applied to the one-living-state reward process of
  `DomainsTest.Biology.Demography.LifetimeReproductiveOutputStatistics`, with reward `2`: an
  individual collects `2` and dies, so `f = (2)`, `N = 1` and `F N = [2]`, and the theorem gives
  `R₀ = ρ₁(newborn) = 2`.
* A two-stage life cycle, on the matrix side: a newborn (stage `0`) becomes an adult (stage `1`)
  with probability `1/2`, and an adult survives one more step with probability `0`, so
  `U = [0 0; 1/2 0]`. Only adults reproduce, `f = (0, 2)`. Then `N = (1 - U)⁻¹ = [1 0; 1/2 1]`,
  `f · N e₀ = 1`, and the next-generation matrix `F N` with `F = e₀ fᵀ` is `[1 2; 0 0]`, with
  spectral radius `R₀ = 1`.
-/

namespace DomainsTest.Biology.Demography.LifetimeReproductiveOutputR0

open Matrix MeasureTheory MathlibExt.Biology.Epidemiology.NextGenerationMatrix
  Domains.Biology.Demography.LifetimeReproductiveOutput
  WantedExt.Biology.LifetimeReproductiveOutputWanted
open DomainsTest.Biology.Demography.LifetimeReproductiveOutputStatistics (pathOf measurable_pathOf
  lifetimeOutput_pathOf isRewardProcess colStochastic spectralRadius_lt)

noncomputable section

-- The witness's reward laws and path laws, under names that do not clash with this file's.
abbrev qW := DomainsTest.Biology.Demography.LifetimeReproductiveOutputStatistics.q
abbrev μW := DomainsTest.Biology.Demography.LifetimeReproductiveOutputStatistics.μ

-- With reward `2`, a transition out of the living state pays `f = (2)` on average, and one out
-- of the dead state pays `0`,
theorem rewardMoments_one_witness :
    rewardMoments (qW (Measure.dirac 2)) 1 = fun _ s => Sum.elim ![(2 : ℝ)] (fun _ => 0) s := by
  funext i s
  rcases s with j | a
  · rw [Fin.fin_one_eq_zero j]
    simp [rewardMoments, DomainsTest.Biology.Demography.LifetimeReproductiveOutputStatistics.q]
  · simp [rewardMoments, DomainsTest.Biology.Demography.LifetimeReproductiveOutputStatistics.q]

-- and the mean lifetime output, computed from the path, is `2`.
theorem mean_witness : lifetimeMoments (μW (Measure.dirac 2)) 1 0 = 2 := by
  have hmap : μW (Measure.dirac 2) 0 = Measure.dirac (pathOf 2) := by
    simp [DomainsTest.Biology.Demography.LifetimeReproductiveOutputStatistics.μ,
      Measure.map_dirac' measurable_pathOf]
  simp [lifetimeMoments, hmap, lifetimeOutput_pathOf]

-- The theorem then gives `R₀ = 2` for `F = e₀ (2)ᵀ` and `U = 0`.
example : R0 (vecMulVec (Pi.single 0 1) ![(2 : ℝ)]) (1 - 0) = 2 := by
  have h := lifetime_reproductive_output_R0 1 1 one_pos one_pos 0 1 colStochastic
    spectralRadius_lt (qW (Measure.dirac 2)) (μW (Measure.dirac 2))
    (isRewardProcess (Measure.dirac 2) fun k _ => integrable_dirac (by simp))
  dsimp only at h
  obtain ⟨-, -, h3⟩ := h 0 ![2] (vecMulVec (Pi.single 0 1) ![2])
    (fun j => by rw [Fin.fin_one_eq_zero j]; norm_num) rfl rewardMoments_one_witness
  rw [← h3, mean_witness]

-- The survival block: a newborn becomes an adult with probability `1/2`.
def U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1 / 2, 0]

-- The fecundities: only adults reproduce.
def f : Fin 2 → ℝ := ![0, 2]

-- The fertility matrix with every offspring born a newborn.
def F : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec (Pi.single 0 1) f

theorem one_sub_U : 1 - U = !![1, 0; -1 / 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U]
  norm_num

theorem N_eq : (1 - U)⁻¹ = !![1, 0; 1 / 2, 1] := by
  rw [one_sub_U]
  refine inv_eq_left_inv ?_
  rw [mul_fin_two, one_fin_two]
  norm_num

theorem F_eq : F = !![0, 2; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F, f, vecMulVec_apply]

-- The mean lifetime output of a newborn, `f · N e₀`, is `1`,
example : f ⬝ᵥ ((1 - U)⁻¹ *ᵥ Pi.single 0 1) = 1 := by
  rw [N_eq]
  simp [f, dotProduct, mulVec, Fin.sum_univ_two]

-- and so is `R₀ = ρ(F N)`.
example : R0 F (1 - U) = 1 := by
  have hFN : (F * (1 - U)⁻¹).map (algebraMap ℝ ℂ) = vecMulVec ![(1 : ℂ), 0] ![1, 2] := by
    rw [F_eq, N_eq, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
  rw [R0, hFN, spectralRadius_vecMulVec]
  simp [dotProduct, Fin.sum_univ_two]

end

end DomainsTest.Biology.Demography.LifetimeReproductiveOutputR0
