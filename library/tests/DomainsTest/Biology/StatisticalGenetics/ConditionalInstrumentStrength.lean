/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.StatisticalGenetics.ConditionalInstrumentStrength
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Conditional instrument strength examples

Tests cover two-variant values of the modified Cochran statistic for the first exposure and, with
the roles interchanged, for the second; a zero variance term; the interchanged statistic at the
reciprocal coefficient; the zero criterion obtained from the adjusted Cochran statistic; a design
whose two association vectors differ in every entry but are proportional; an identified design;
a single variant; and the covariance-free bound on a concrete family.
-/

open Domains.Biology.StatisticalGenetics.ConditionalInstrumentStrength
open WantedExt.Biology.MultivariableMendelianRandomizationWanted

namespace DomainsTest.Biology.ConditionalInstrumentStrength

-- Variance terms `1 + 4 - 0 = 5` and `2 + 4 - 4 = 2`, residuals `1` and `-1`: `1/5 + 1/2`.
example : modifiedCochranQ 2 ![3, 1] ![1, 1] ![1, 2] ![1, 1] ![0, 1] = 7 / 10 := by
  norm_num [modifiedCochranQ, modifiedCochranVariance, Fin.sum_univ_two]

-- The same summaries with the exposures interchanged and `δ' = 1`: variance terms `2` and `1`,
-- residuals `-2` and `0`.
example : modifiedCochranQ 1 ![1, 1] ![3, 1] ![1, 1] ![1, 2] ![0, 1] = 2 := by
  norm_num [modifiedCochranQ, modifiedCochranVariance, Fin.sum_univ_two]

-- A perfectly correlated variant with `δ = 1` has variance term `1 + 1 - 2 = 0`, so its nonzero
-- residual contributes zero.
example : modifiedCochranQ (ι := Fin 1) 1 ![5] ![0] ![1] ![1] ![1] = 0 := by
  norm_num [modifiedCochranQ, modifiedCochranVariance]

-- For `δ ≠ 0`, the second exposure's statistic at `1 / δ` equals the first exposure's at `δ`.
example {ι : Type*} [Fintype ι] (δ : ℝ) (hδ : δ ≠ 0) (x₁ x₂ v₁ v₂ c : ι → ℝ) :
    modifiedCochranQ δ⁻¹ x₂ x₁ v₂ v₁ c = modifiedCochranQ δ x₁ x₂ v₁ v₂ c := by
  unfold modifiedCochranQ modifiedCochranVariance
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← div_div_div_cancel_right₀ (pow_ne_zero 2 hδ) ((x₁ j - δ * x₂ j) ^ 2)]
  congr 1 <;> field_simp <;> ring

-- With positive variance terms, the statistic vanishes exactly when every first-exposure
-- estimate is `δ` times the second-exposure estimate (through the adjusted Cochran statistic).
example {ι : Type*} [Fintype ι] (δ : ℝ) (x₁ x₂ v₁ v₂ c : ι → ℝ)
    (hv : ∀ j, 0 < modifiedCochranVariance δ (v₁ j) (v₂ j) (c j)) :
    modifiedCochranQ δ x₁ x₂ v₁ v₂ c = 0 ↔ ∀ j, x₁ j = δ * x₂ j := by
  rw [modifiedCochranQ_eq_adjustedCochranQ,
    MendelianRandomization.adjustedCochranQ_eq_zero_iff _ _ _ _ _ _ _ _ _ fun j ↦ by
      simpa [MendelianRandomization.adjustedVariance, modifiedCochranVariance,
        mul_comm, mul_left_comm, sub_eq_add_neg] using hv j]
  refine forall_congr' fun j ↦ ?_
  simp only [Pi.zero_apply]
  constructor <;> intro h <;> linarith

-- The association vectors `(2, 4)` and `(1, 2)` differ in both entries, yet they are
-- proportional: the design has rank at most one and no pair is identifiable.
example (bY : Fin 2 → ℝ) (θ : Fin 2 → ℝ) (r : Fin 2 → ℝ) :
    (!![2, 1; 4, 2] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 ∧
      ¬ Identifiable (!![2, 1; 4, 2] : Matrix (Fin 2) (Fin 2) ℝ) bY θ r := by
  have hprop : ∀ j, (!![2, 1; 4, 2] : Matrix (Fin 2) (Fin 2) ℝ) j 0 =
      2 * (!![2, 1; 4, 2] : Matrix (Fin 2) (Fin 2) ℝ) j 1 := by
    intro j
    fin_cases j <;> norm_num
  obtain ⟨hrank, -, hnot, -⟩ := underidentified_of_proportional _ 2 hprop
  exact ⟨hrank, hnot bY θ r⟩

-- Two variants with associations `(1, 0)` and `(0, 1)` determine the direct effects.
example (bY r : Fin 2 → ℝ) (θ θ' : Fin 2 → ℝ)
    (hfit : Fits (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) bY θ r)
    (hfit' : Fits (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) bY θ' r) : θ = θ' :=
  (fits_unique_iff_exists_minor_ne_zero _).mpr ⟨0, 1, by norm_num⟩ bY r θ θ' hfit hfit'

-- A single variant never determines the two direct effects.
example (B : Matrix (Fin 1) (Fin 2) ℝ) :
    ¬ ∀ (bY r : Fin 1 → ℝ) (θ θ' : Fin 2 → ℝ), Fits B bY θ r → Fits B bY θ' r → θ = θ' := by
  rw [fits_unique_iff_exists_minor_ne_zero]
  rintro ⟨j, k, h⟩
  apply h
  fin_cases j
  fin_cases k
  ring

-- Unit variances, `δ = 1` and covariances `1/10` and `-1/10`: dropping them changes the
-- statistic by at most a tenth of its value.
example (x₁ x₂ : Fin 2 → ℝ) :
    |modifiedCochranQ 1 x₁ x₂ ![1, 1] ![1, 1] 0 -
        modifiedCochranQ 1 x₁ x₂ ![1, 1] ![1, 1] ![1 / 10, -1 / 10]| ≤
      1 / 10 * modifiedCochranQ 1 x₁ x₂ ![1, 1] ![1, 1] ![1 / 10, -1 / 10] := by
  refine abs_modifiedCochranQ_zero_cov_sub_le 1 (1 / 10) x₁ x₂ _ _ _ (by norm_num) ?_ ?_
  · intro j
    fin_cases j <;> norm_num [modifiedCochranVariance]
  · intro j
    fin_cases j <;> norm_num [abs_of_nonneg, abs_of_nonpos]

end DomainsTest.Biology.ConditionalInstrumentStrength
