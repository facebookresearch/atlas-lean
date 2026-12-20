/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.FootlooseCapitalVerticalLinkages
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for the footloose-capital model with vertical linkages

* The preferences are those of Krugman's core–periphery model.
* For `0 < μ < 1 < σ`, `T > 1` and `0 < α < 1`, there are positively many unskilled workers, and
  the freeness of trade lies in `(0, 1)`.
* For any `γ`, any `μ ≠ 0`, `σ > 0`, `T ≥ 0` and `α ≠ 1`: at the even split of the capital, the
  price-index terms `D = ((1 + T ^ (1 - σ)) / 2) ^ (1 / (1 - α))`, capital rewards `1` and spending
  `σ / 2` form an instantaneous equilibrium. So the even split is an interior steady state;
  capital does not move there, and the natural variables are all `1`.
* There is no instantaneous equilibrium at the share `2`, which lies outside `[0, 1]`.
-/

open Set Domains.Economics.FootlooseCapitalVerticalLinkages

namespace DomainsTest.Economics.FootlooseCapitalVerticalLinkages

variable (μ σ T γ α : ℝ)

-- The preferences are those of Krugman's core–periphery model.
example : (modelData μ σ T γ α).utility =
    (Domains.Economics.KrugmanCorePeriphery.modelData μ σ T γ).utility := rfl

example : (modelData μ σ T γ α).compositeConsumption =
    (Domains.Economics.KrugmanCorePeriphery.modelData μ σ T γ).compositeConsumption := rfl

-- For `0 < μ < 1 < σ` and `0 < α < 1` there are positively many unskilled workers.
example (hμ : μ ∈ Ioo 0 1) (hσ : 1 < σ) (hα : α ∈ Ioo 0 1) :
    0 < (modelData μ σ T γ α).unskilledLabor := by
  change 0 < ((1 - α) * σ + α - μ) / μ
  obtain ⟨hμ0, hμ1⟩ := hμ
  obtain ⟨hα0, hα1⟩ := hα
  apply div_pos _ hμ0
  nlinarith

-- For `σ > 1` and `T > 1` the freeness of trade lies in `(0, 1)`.
example (hσ : 1 < σ) (hT : 1 < T) : (modelData μ σ T γ α).freeness ∈ Ioo 0 1 :=
  ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg hT (by linarith)⟩

/-- The symmetric instantaneous equilibrium at the even split: price-index terms
$D = ((1 + T^{1-\sigma})/2)^{1/(1-\alpha)}$, capital rewards $1$ and spending $\sigma/2$. -/
noncomputable def symmetricData : InstantaneousData :=
  let D := ((1 + T ^ (1 - σ)) / 2) ^ (1 / (1 - α))
  ⟨D, D, 1, 1, σ / 2, σ / 2⟩

-- At the even split, `symmetricData` is an instantaneous equilibrium.
theorem isInstantaneous_symmetricData (hμ : μ ≠ 0) (hσ : 0 < σ) (hT : 0 ≤ T) (hα : α ≠ 1) :
    (modelData μ σ T γ α).IsInstantaneous (1 / 2) (symmetricData σ T α) := by
  set φ : ℝ := T ^ (1 - σ) with hφ
  have hφ0 : 0 ≤ φ := Real.rpow_nonneg hT _
  set b : ℝ := (1 + φ) / 2 with hb
  have hb0 : 0 < b := by positivity
  have hα' : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  set D : ℝ := b ^ (1 / (1 - α)) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hb0 _
  -- `D ^ α = b ^ (α / (1 - α))`.
  have hDα : D ^ α = b ^ (α / (1 - α)) := by
    rw [hD, ← Real.rpow_mul hb0.le]
    congr 1
    field_simp
  -- `b * D ^ α = D`.
  have hfix : b * D ^ α = D := by
    rw [hDα, hD, show (1 : ℝ) / (1 - α) = 1 + α / (1 - α) by field_simp; ring,
      Real.rpow_add hb0, Real.rpow_one]
  -- `D ^ α / D = 1 / b`.
  have hratio : D ^ α / D = 1 / b := by
    rw [hDα, hD, ← Real.rpow_sub hb0, show α / (1 - α) - 1 / (1 - α) = -1 by
      field_simp
      ring, Real.rpow_neg_one, one_div]
  have hs : symmetricData σ T α = ⟨D, D, 1, 1, σ / 2, σ / 2⟩ := rfl
  rw [hs]
  refine ⟨⟨by norm_num, by norm_num⟩, hD0, hD0, one_pos, one_pos, by positivity, by positivity,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change σ / 2 = μ * (((1 - α) * σ + α - μ) / μ + (1 / 2 * 1 + (1 - 1 / 2) * 1)) / 2 +
      α * (σ - 1) * (1 / 2) * 1
    field_simp
    ring
  · change σ / 2 = μ * (((1 - α) * σ + α - μ) / μ + (1 / 2 * 1 + (1 - 1 / 2) * 1)) / 2 +
      α * (σ - 1) * (1 - 1 / 2) * 1
    field_simp
    ring
  · change D = 1 / 2 * D ^ α + φ * (1 - 1 / 2) * D ^ α
    linear_combination -hfix + D ^ α * hb
  · change D = φ * (1 / 2) * D ^ α + (1 - 1 / 2) * D ^ α
    linear_combination -hfix + D ^ α * hb
  · change σ * 1 = D ^ α * (σ / 2 / D + φ * (σ / 2 / D))
    have : D ^ α * (σ / 2 / D + φ * (σ / 2 / D)) = σ * b * (D ^ α / D) := by
      rw [hb]
      ring
    rw [this, hratio]
    field_simp
  · change σ * 1 = D ^ α * (φ * (σ / 2 / D) + σ / 2 / D)
    have : D ^ α * (φ * (σ / 2 / D) + σ / 2 / D) = σ * b * (D ^ α / D) := by
      rw [hb]
      ring
    rw [this, hratio]
    field_simp

-- So the even split is an interior steady state.
example (hμ : μ ≠ 0) (hσ : 0 < σ) (hT : 0 ≤ T) (hα : α ≠ 1) :
    (1 / 2 : ℝ) ∈ (modelData μ σ T γ α).interiorSteadyStates :=
  ⟨⟨by norm_num, by norm_num⟩, symmetricData σ T α,
    isInstantaneous_symmetricData μ σ T γ α hμ hσ hT hα, rfl⟩

-- Capital does not move at the symmetric instantaneous equilibrium.
example : (modelData μ σ T γ α).migration (1 / 2) (symmetricData σ T α) = 0 := by
  change γ * (1 / 2) * (1 - 1 / 2) * (1 - 1) = 0
  ring

-- At the symmetric instantaneous equilibrium the natural variables are all `1`.
example (hσ : 0 < σ) (hT : 0 ≤ T) :
    (modelData μ σ T γ α).naturalVariables (1 / 2) (symmetricData σ T α) = (1, 1, 1, 1) := by
  have hD0 : 0 < ((1 + T ^ (1 - σ)) / 2) ^ (1 / (1 - α)) :=
    Real.rpow_pos_of_pos (by have := Real.rpow_nonneg hT (1 - σ); positivity) _
  change (1 / 2 * 1 / ((1 - 1 / 2) * 1), σ / 2 / (σ / 2),
    ((1 + T ^ (1 - σ)) / 2) ^ (1 / (1 - α)) / ((1 + T ^ (1 - σ)) / 2) ^ (1 / (1 - α)),
    (1 : ℝ) / 1) = (1, 1, 1, 1)
  rw [div_self (by positivity : σ / 2 ≠ 0), div_self hD0.ne']
  norm_num

-- There is no instantaneous equilibrium at the share `2`, which lies outside `[0, 1]`.
example (e : InstantaneousData) : ¬ (modelData μ σ T γ α).IsInstantaneous 2 e := by
  rintro ⟨⟨-, h⟩, -⟩
  norm_num at h

end DomainsTest.Economics.FootlooseCapitalVerticalLinkages
