/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ReproductionNumberInfimum

/-! Test the transition sign, the strict stability boundary and the zero infimum. -/

open Matrix MathlibExt.Biology.Epidemiology MathlibExt.Biology.Epidemiology.NextGenerationMatrix

namespace DomainsTest.Biology.Epidemiology.ReproductionNumberInfimum

private def scalarModel {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) : InfectionLinearization (Fin 1) where
  F := β • 1
  V := -(γ • 1)
  infection_nonneg := smul_one_nonneg hβ
  stable := by rw [neg_neg]; exact isNonsingularMMatrix_smul_one hγ

-- A transmission rate of six and a loss rate of two give a threshold of three.
example : ¬ ((6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (3 : ℝ) • (-((2 : ℝ) • 1))).IsHurwitz := by
  let p := scalarModel (β := 6) (γ := 2) (by norm_num) (by norm_num)
  change ¬ (p.F + (3 : ℝ) • p.V).IsHurwitz
  rw [p.isHurwitz_add_smul_iff (by norm_num)]
  simp only [p, scalarModel, neg_neg]
  rw [R0_smul_one_of_nonneg] <;> norm_num

-- A zero infection rate gives a zero infimum despite the strict constraint on r.
example :
    let p := scalarModel (β := 0) (γ := 1) le_rfl one_pos
    sInf {r : ℝ | 0 < r ∧ (p.F + r • p.V).IsHurwitz} = 0 := by
  intro p
  rw [← p.R0_eq_stability_infimum]
  simp only [p, scalarModel, neg_neg]
  rw [R0_smul_one_of_nonneg] <;> norm_num

-- The vector constraint gives the same threshold with the opposite sign on V's diagonal.
example {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    let p := scalarModel hβ hγ
    sInf {r : ℝ | 0 < r ∧ ∃ w : Fin 1 → ℝ, (∀ i, 0 < w i) ∧
      ∀ i, ((p.F + r • (p.V + diagonal (fun j => -p.V j j))) *ᵥ w) i /
        (r * (-p.V i i) * w i) ≤ 1} = β / γ := by
  intro p
  rw [← p.R0_eq_positive_vector_infimum]
  simp only [p, scalarModel, neg_neg]
  exact R0_smul_one_of_nonneg hβ hγ

end DomainsTest.Biology.Epidemiology.ReproductionNumberInfimum
