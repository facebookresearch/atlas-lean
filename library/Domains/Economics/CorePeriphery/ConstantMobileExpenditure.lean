/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.KrugmanCorePeriphery

/-!
# Constant mobile expenditure in the core–periphery model

In every instantaneous equilibrium of Krugman's core–periphery model, the skilled workers'
aggregate nominal expenditure `λ w₁ + (1 - λ) w₂` is `1`, whatever their share `λ` in region `1`.
Multiplying each region's wage equation by the share of the skilled workers there and by its wage
to the power `1 - σ`, and adding, gives `λ w₁ + (1 - λ) w₂ = Y₁ + Y₂` by the price-index
equations; the income equations then give `(1 - μ) (λ w₁ + (1 - λ) w₂) = 1 - μ`.

## Main results

* `Domains.Economics.KrugmanCorePeriphery.mobile_expenditure_eq_one`: the skilled workers'
  aggregate nominal expenditure is `1` in every instantaneous equilibrium.

## References

* [F. Robert-Nicoud, *The structure of simple 'New Economic Geography' models (or, On identical
  twins)* (§2.6, Step 1, (16), p. 211)][robertnicoud2005structure]
-/

@[expose] public section

namespace Domains.Economics.KrugmanCorePeriphery

open WantedExt.Economics.KrugmanCorePeripheryWanted

/-- **Constant mobile expenditure in the core–periphery model.** In Krugman's core–periphery
model with expenditure share $0 < \mu < 1$, elasticity of substitution $\sigma > 1$, iceberg trade
cost $T > 1$ and migration speed $\gamma > 0$, fix a share $\lambda \in [0, 1]$ of the skilled
workers in region $1$ and let $(Y_1, Y_2, G_1, G_2, w_1, w_2)$, with $G_j, w_j > 0$, solve the
instantaneous equilibrium system. Then the skilled workers' aggregate nominal expenditure is
constant:

$$\lambda w_1 + (1 - \lambda) w_2 = 1.$$

Source: [F. Robert-Nicoud, *The structure of simple 'New Economic Geography' models (or, On
identical twins)* (§2.6, Step 1, (16), p. 211)][robertnicoud2005structure], for the instantaneous
equilibria (11) (p. 210). -/
theorem mobile_expenditure_eq_one (μ σ T γ : ℝ) (hμ : μ ∈ Set.Ioo 0 1) (hσ : 1 < σ) (hT : 1 < T)
    (hγ : 0 < γ) {lam : ℝ} {e : InstantaneousData}
    (he : (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsInstantaneous lam e) :
    lam * e.wage₁ + (1 - lam) * e.wage₂ = 1 := by
  obtain ⟨-, -, -, -, -, -, hinst, -⟩ := (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).2
  obtain ⟨-, hw₁, hw₂, hG₁, hG₂, hY₁, hY₂, hP₁, hP₂, hW₁, hW₂⟩ := (hinst lam e).1 he
  have hT0 : (0 : ℝ) ≤ T := by linarith
  rw [Real.mul_rpow hT0 hw₂.le] at hP₁
  rw [Real.mul_rpow hT0 hw₁.le] at hP₂
  have k₁ : e.wage₁ ^ σ * e.wage₁ ^ (1 - σ) = e.wage₁ := by
    rw [← Real.rpow_add hw₁, add_sub_cancel, Real.rpow_one]
  have k₂ : e.wage₂ ^ σ * e.wage₂ ^ (1 - σ) = e.wage₂ := by
    rw [← Real.rpow_add hw₂, add_sub_cancel, Real.rpow_one]
  have g₁ : e.priceIndex₁ ^ (σ - 1) * e.priceIndex₁ ^ (1 - σ) = 1 := by
    rw [← Real.rpow_add hG₁, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  have g₂ : e.priceIndex₂ ^ (σ - 1) * e.priceIndex₂ ^ (1 - σ) = 1 := by
    rw [← Real.rpow_add hG₂, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  -- The expenditure equals the total income `Y₁ + Y₂`.
  have key : lam * e.wage₁ + (1 - lam) * e.wage₂ = e.income₁ + e.income₂ := by
    linear_combination (-lam) * k₁ - (1 - lam) * k₂ + lam * e.wage₁ ^ (1 - σ) * hW₁ +
      (1 - lam) * e.wage₂ ^ (1 - σ) * hW₂ - e.income₁ * e.priceIndex₁ ^ (σ - 1) * hP₁ -
      e.income₂ * e.priceIndex₂ ^ (σ - 1) * hP₂ + e.income₁ * g₁ + e.income₂ * g₂
  have h : (1 - μ) * (lam * e.wage₁ + (1 - lam) * e.wage₂ - 1) = 0 := by
    linear_combination key + hY₁ + hY₂
  have hμ1 : 1 - μ ≠ 0 := sub_ne_zero.2 (ne_of_gt hμ.2)
  linarith [(mul_eq_zero.1 h).resolve_left hμ1]

end Domains.Economics.KrugmanCorePeriphery
