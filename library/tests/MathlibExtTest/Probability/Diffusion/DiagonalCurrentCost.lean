/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Diffusion.DiagonalCurrentCost
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open ProbabilityTheory MeasureTheory

-- Unequal mobilities and a non-unit density: 9/(1·2) + 16/(4·2).
example : diagonalCurrentCost ![1, 4] 2 ![3, -4] = 13 / 2 := by
  norm_num [diagonalCurrentCost, Fin.sum_univ_two]

-- Strict positivity in the zero-cost characterization is essential.
example : diagonalCurrentCost ![0, 1] 1 ![1, 0] = 0 := by
  norm_num [diagonalCurrentCost, Fin.sum_univ_two]

-- A finite integral of zero sees currents only up to almost-everywhere equality.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ : X → ℝ) (j : X → Fin 2 → ℝ)
    (hp : ∀ᵐ x ∂μ, 0 < ρ x) (hi : Integrable (fun x ↦ diagonalCurrentCost ![1, 4] (ρ x) (j x)) μ)
    (hz : (∫ x, diagonalCurrentCost ![1, 4] (ρ x) (j x) ∂μ) = 0) :
    ∀ᵐ x ∂μ, j x 1 = 0 := by
  have hd : ∀ i : Fin 2, (0 : ℝ) < ![1, 4] i := Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  exact ((integral_diagonalCurrentCost_eq_zero_iff hd hp hi).mp hz).mono fun x hx ↦ hx 1
