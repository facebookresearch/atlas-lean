/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GaussianEigenvalueDensity
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-! # Two-dimensional checks on the Gaussian eigenvalue normalizer and the ordered law -/

open MathlibExt.Probability.GaussianEigenvalueDensityWanted

example : gaussianEigenvalueNormalizer 2 2 = Real.pi / 2 := by
  have hΓ₂ : Real.Gamma 2 = 1 := calc
    Real.Gamma 2 = Real.Gamma ((1 : ℕ) + 1 : ℝ) := by norm_num
    _ = ((1 : ℕ).factorial : ℝ) := Real.Gamma_nat_eq_factorial 1
    _ = 1 := by norm_num [Nat.factorial]
  have hΓ : Real.Gamma 3 = 2 := calc
    Real.Gamma 3 = Real.Gamma ((2 : ℕ) + 1 : ℝ) := by norm_num
    _ = ((2 : ℕ).factorial : ℝ) := Real.Gamma_nat_eq_factorial 2
    _ = 2 := by norm_num [Nat.factorial]
  calc
    gaussianEigenvalueNormalizer 2 2 = (2 * Real.pi) * (1 / 4) * 2 / 2 := by
      norm_num [gaussianEigenvalueNormalizer, Fin.prod_univ_two, Nat.factorial, Real.rpow_two,
        hΓ₂, hΓ]
    _ = Real.pi / 2 := by ring

private lemma tied_pair_density (β a : ℝ) : gaussianEigenvalueDensity β 2 (fun _ => a) = 0 := by
  apply Set.indicator_of_notMem
  intro h
  exact lt_irrefl a (h (show (0 : Fin 2) < 1 by decide))

open MeasureTheory ProbabilityTheory
open scoped NNReal

-- At size two the normalized complex ensemble has variances 1/2 and 1/4.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hH : ∀ ω, (H ω).IsHermitian)
    (hi : iIndepFun (gueCoordinate H) P)
    (hl : ∀ q, HasLaw (gueCoordinate H q)
      (gaussianReal 0 (match q with | .inl _ => (1 / 2 : ℝ≥0) | .inr _ => 1 / 4)) P) :
    HasLaw (fun ω => increasingEigenvalues (hH ω))
      (volume.withDensity (gaussianEigenvalueDensity 2 2)) P := by
  apply (joint_eigenvalue_density_gaussian P (by decide) 2 (Or.inr rfl) H hH
    (Or.inr ⟨rfl, hi, ?_⟩)).2.2.1
  intro q
  cases q with
  | inl i => exact hl (.inl i)
  | inr j =>
    change HasLaw (gueCoordinate H (.inr j)) (gaussianReal 0 (1 / (2 * (2 : ℝ≥0)))) P
    rw [show (2 : ℝ≥0) * 2 = 4 by norm_num]
    exact hl (.inr j)
