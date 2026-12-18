/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.NoisePowerSpectralDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # One-species fixtures for the Leverrier–Faddeev recursion of the noise spectrum -/

open WantedExt.Biology.NoisePowerSpectralDensityWanted

-- One species: the recursion gives `q₀ = J²` and `q₁ = 1`, so the denominator is `J² + ω²`.
private theorem psdDenominator_fin_one (J C : Matrix (Fin 1) (Fin 1) ℝ) (ω : ℝ) :
    psdDenominator J C ω = J 0 0 ^ 2 + ω ^ 2 := by
  simp [psdDenominator, Finset.sum_range_succ, levq, levQ, hist, descStep, initState,
    Matrix.trace_fin_one, Matrix.mul_apply, Function.update]
  ring

-- One species: the only numerator coefficient is the input covariance itself.
private theorem levP_fin_one (J C : Matrix (Fin 1) (Fin 1) ℝ) : levP J C 0 = C := by
  ext i j
  fin_cases i; fin_cases j
  simp [levP, hist, descStep, initState]

-- The recursion never divides, so the denominator coefficients are defined for every `J`,
-- stable or not.
example : psdDenominator !![(-3 : ℝ)] !![1] 2 = 13 := by
  rw [psdDenominator_fin_one]
  norm_num

-- One species at a stable fixed point: the theorem gives `S(ω) = C / (J² + ω²)`, a real even
-- function of `ω`.
example (J C : Matrix (Fin 1) (Fin 1) ℝ) (hJ : 0 < J 0 0) (ω : ℝ) :
    psdMatrix J C ω 0 0 = ((C 0 0 / (J 0 0 ^ 2 + ω ^ 2) : ℝ) : ℂ) := by
  have hroots : (J.map Complex.ofReal).charpoly.roots = {(J 0 0 : ℂ)} := by
    rw [show (J.map Complex.ofReal).charpoly = Polynomial.X - Polynomial.C (J 0 0 : ℂ) by
      simp [Matrix.charpoly]]
    exact Polynomial.roots_X_sub_C _
  have hC : C.IsSymm := by
    ext i j
    fin_cases i; fin_cases j
    rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hω⟩ :=
    psd_leverrier_faddeev_recursion J C hC (by rw [hroots]; simpa using hJ)
  obtain ⟨-, hS, -, -⟩ := hω ω
  rw [hS, psdDenominator_fin_one]
  simp [psdNumerator, levP_fin_one]
  ring
