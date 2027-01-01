/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ThinShellBoundsGuedonMilman2011WidthBound

public section

open MeasureTheory MathlibExt.Probability.ThinShell
open scoped ENNReal

/-! The statement itself. -/

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    thinShellWidth n ≤ ENNReal.ofReal (C * Real.rpow (n : ℝ) (1 / 3)) :=
  guedonMilman2011_width_bound

/-! The thin-shell width is finite in every large enough dimension. -/

example : ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → thinShellWidth n < ⊤ := by
  obtain ⟨C, _, N, hN, h⟩ := guedonMilman2011_width_bound
  exact ⟨N, hN, fun n hn => (h n hn).trans_lt ENNReal.ofReal_lt_top⟩

/-! Squaring a width bound bounds the radius fluctuation of each isotropic log-concave law. -/

private lemma fluctuation_le_of_width_le {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsIsotropicLogConcave μ) {B : ℝ≥0∞} (h : thinShellWidth n ≤ B) :
    (∫⁻ x, ENNReal.ofReal ((‖x‖ - Real.sqrt (n : ℝ)) ^ 2) ∂μ) ≤ B ^ (2 : ℝ) := by
  have hw := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  have hs : (∫⁻ x, ENNReal.ofReal ((‖x‖ - Real.sqrt (n : ℝ)) ^ 2) ∂μ) ≤
      thinShellWidth n ^ (2 : ℝ) := by
    change _ ≤ ((sSup {v | ∃ ν : Measure (EuclideanSpace ℝ (Fin n)),
      IsIsotropicLogConcave ν ∧
        (∫⁻ x, ENNReal.ofReal ((‖x‖ - Real.sqrt (n : ℝ)) ^ 2) ∂ν) = v}) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    exact le_sSup ⟨μ, hμ, rfl⟩
  exact hs.trans hw

/-! Each isotropic log-concave law in a large dimension has radius fluctuation at most
`C ^ 2 * n ^ (2 / 3)`, the square of the width bound. -/

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
      (∫⁻ x, ENNReal.ofReal ((‖x‖ - Real.sqrt (n : ℝ)) ^ 2) ∂μ) ≤
        ENNReal.ofReal (C * Real.rpow (n : ℝ) (1 / 3)) ^ (2 : ℝ) := by
  obtain ⟨C, hC, N, hN, h⟩ := guedonMilman2011_width_bound
  exact ⟨C, hC, N, hN, fun n hn _ hμ => fluctuation_le_of_width_le hμ (h n hn)⟩

/-! The bound applied to the standard Gaussian in a large dimension. -/

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧
    (∫⁻ x, ENNReal.ofReal ((‖x‖ - Real.sqrt (N : ℝ)) ^ 2)
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))) ≤
        ENNReal.ofReal (C * Real.rpow (N : ℝ) (1 / 3)) ^ (2 : ℝ) := by
  obtain ⟨C, hC, N, hN, h⟩ := guedonMilman2011_width_bound
  exact ⟨C, hC, N, hN, fluctuation_le_of_width_le
    (stdGaussian_isotropic_variance N (by omega)).1 (h N le_rfl)⟩
