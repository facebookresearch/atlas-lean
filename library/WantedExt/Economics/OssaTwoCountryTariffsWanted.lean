/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Ossa's two-country model of tariffs with production relocation -/

@[expose] public section

open MeasureTheory

namespace WantedExt.Economics.OssaTwoCountryTariffsWanted

structure EquilibriumData where
  varietyMass₁ : ℝ
  varietyMass₂ : ℝ
  priceIndex₁ : ℝ
  priceIndex₂ : ℝ

def EquilibriumConditions (L₁ L₂ σ μ p q T₂₁ T₁₂ : ℝ) (e : EquilibriumData) : Prop :=
  0 < e.varietyMass₁ ∧ 0 < e.varietyMass₂ ∧
  0 < e.priceIndex₁ ∧ 0 < e.priceIndex₂ ∧
  e.priceIndex₁ = (e.varietyMass₁ * p ^ (1 - σ) +
    e.varietyMass₂ * (p * T₂₁) ^ (1 - σ)) ^ (1 / (1 - σ)) ∧
  e.priceIndex₂ = (e.varietyMass₁ * (p * T₁₂) ^ (1 - σ) +
    e.varietyMass₂ * p ^ (1 - σ)) ^ (1 / (1 - σ)) ∧
  q = p ^ (-σ) * e.priceIndex₁ ^ (σ - 1) * μ * L₁ +
    p ^ (-σ) * T₁₂ ^ (1 - σ) * e.priceIndex₂ ^ (σ - 1) * μ * L₂ ∧
  q = p ^ (-σ) * T₂₁ ^ (1 - σ) * e.priceIndex₁ ^ (σ - 1) * μ * L₁ +
    p ^ (-σ) * e.priceIndex₂ ^ (σ - 1) * μ * L₂

structure ModelData where
  utility : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ
  manufacturingLabor : ℝ → ℝ
  nonmanufacturingLabor : ℝ → ℝ
  wage : ℝ × ℝ
  nonmanufacturingPrice : ℝ × ℝ
  nonmanufacturingTradeCost : ℝ
  tradeFactor : ℝ → ℝ
  tariffRevenue : ℝ → ℝ → ℝ
  breakevenOutput : ℝ
  factoryPrice : ℝ
  indirectUtility : ℝ → ℝ → ℝ
  welfare : EquilibriumData → ℝ × ℝ
  IsEquilibrium : ℝ → ℝ → EquilibriumData → Prop
  IsParetoEfficient : ℝ → ℝ → Prop

/-- **Ossa's two-country model of tariffs with production relocation.** For labor
endowments `0 < L₁, L₂`, elasticity `1 < σ`, manufacturing expenditure share
`μ ∈ (0, 1)`, technology `0 < f, c`, transport cost `1 < θ` and a finite real
tariff cap `0 < tbar`, assume
`(L_j / (L₁ + L₂)) ^ (1 / (1 - σ)) ≤ θ` for `j = 1, 2` and
`μ ≤ 1 - θ ^ (1 - σ)`. Each country has `L_j` workers supplying unit labor.

Preferences are
`((∫ v in 0..n₁, m₁ v ^ ((σ - 1) / σ)) +
(∫ v in 0..n₂, m₂ v ^ ((σ - 1) / σ))) ^
(μ * σ / (σ - 1)) * Y ^ (1 - μ)` for `n₁, n₂, Y ≥ 0`, profiles nonnegative
on `[0, n_i]`, and powered profiles interval-integrable for Lebesgue measure.
Powered-profile integrability is a formal domain convention. For `n ≥ 0`,
Mathlib's interval integral uses `(0, n]`; Lebesgue-null endpoints do not change
integrability or the integral. All powers are real powers, and the functions
are specified only on the stated domains.

Manufacturing labor is `f + c * q` for output `q ≥ 0`; nonmanufacturing labor
is output for output `l ≥ 0`. Nonmanufacturing trade factor is `1`, its price
is `(1, 1)`, and wages are `(1, 1)`. A manufacturing shipment requires
`θ * (1 + t)` units per unit arriving, with `t ∈ [0, tbar]`; tariffs raise no
revenue. Monopolistic competition, free entry and competitive nonmanufacturing
production motivate these equations; optimization behavior is not formalized.

Break-even output is `q = f * (σ - 1) / c` and factory price is
`p = σ * c / (σ - 1)`. Equilibrium means admissible tariffs `t₂₁, t₁₂`, positive
variety masses `n₁, n₂` and price indices `G₁, G₂`, and the equations
`G₁ = (n₁ * p ^ (1 - σ) + n₂ * (p * θ * (1 + t₂₁)) ^ (1 - σ)) ^ (1 / (1 - σ))`,
`G₂ = (n₁ * (p * θ * (1 + t₁₂)) ^ (1 - σ) + n₂ * p ^ (1 - σ)) ^ (1 / (1 - σ))`,
`q = p ^ (-σ) * G₁ ^ (σ - 1) * μ * L₁ +
p ^ (-σ) * (θ * (1 + t₁₂)) ^ (1 - σ) * G₂ ^ (σ - 1) * μ * L₂`, and
`q = p ^ (-σ) * (θ * (1 + t₂₁)) ^ (1 - σ) * G₁ ^ (σ - 1) * μ * L₁ +
p ^ (-σ) * G₂ ^ (σ - 1) * μ * L₂`.
The predicate neither selects a solution nor derives firms' decisions.

Indirect utility is `μ ^ μ * (1 - μ) ^ (1 - μ) * I * G ^ (-μ)` for income
`I ≥ 0` and price index `G > 0`; for every real quadruple `(n₁, n₂, G₁, G₂)`, country j's
welfare is the indirect utility at income `I = L_j` and price index `G = G_j`, i.e.
`welfare e = (indirectUtility L₁ G₁, indirectUtility L₂ G₂)`.
A tariff pair is Pareto efficient if it is admissible and every equilibrium
at it is undominated by any equilibrium at an admissible pair giving both
countries weakly greater welfare and one strictly greater welfare. Quantifying
over equilibria is a formal convention and does not assume uniqueness.

Source: R. Ossa, "A “new trade” theory of GATT/WTO negotiations",
Journal of Political Economy 119(1):122–152 (2011),
https://doi.org/10.1086/659371, published version, Section II.A.1 (preferences
(1), technologies (2)–(3), trade costs and tariffs), Section II.A.2 (numeraire,
market clearing (4)–(5), break-even output, prices and price indices), the
welfare expression after (8)–(9), and Appendix A.1 (parameter restrictions). -/
def_wanted ossaTwoCountryTariffsModel (L₁ L₂ σ μ f c θ tbar : ℝ)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hσ : 1 < σ) (hμ : μ ∈ Set.Ioo 0 1)
    (hf : 0 < f) (hc : 0 < c)
    (hθ : 1 < θ) (htbar : 0 < tbar)
    (hman₁ : (L₁ / (L₁ + L₂)) ^ (1 / (1 - σ)) ≤ θ)
    (hman₂ : (L₂ / (L₁ + L₂)) ^ (1 / (1 - σ)) ≤ θ)
    (hnonman : μ ≤ 1 - θ ^ (1 - σ)) :
    { data : ModelData //
      (∀ (m₁ m₂ : ℝ → ℝ) (n₁ n₂ Y : ℝ), 0 ≤ n₁ → 0 ≤ n₂ →
        (∀ v ∈ Set.Icc 0 n₁, 0 ≤ m₁ v) →
        (∀ v ∈ Set.Icc 0 n₂, 0 ≤ m₂ v) →
        IntervalIntegrable (fun v => m₁ v ^ ((σ - 1) / σ)) volume 0 n₁ →
        IntervalIntegrable (fun v => m₂ v ^ ((σ - 1) / σ)) volume 0 n₂ →
        0 ≤ Y →
        data.utility m₁ m₂ n₁ n₂ Y =
          ((∫ v in (0 : ℝ)..n₁, m₁ v ^ ((σ - 1) / σ)) +
            (∫ v in (0 : ℝ)..n₂, m₂ v ^ ((σ - 1) / σ))) ^ (μ * σ / (σ - 1)) *
          Y ^ (1 - μ)) ∧
      ((∀ q : ℝ, 0 ≤ q → data.manufacturingLabor q = f + c * q) ∧
        (∀ l : ℝ, 0 ≤ l → data.nonmanufacturingLabor l = l) ∧
        data.wage = (1, 1) ∧
        data.nonmanufacturingPrice = (1, 1) ∧
        data.nonmanufacturingTradeCost = 1) ∧
      ((∀ t ∈ Set.Icc 0 tbar, data.tradeFactor t = θ * (1 + t)) ∧
        (∀ t₂₁ t₁₂ : ℝ, t₂₁ ∈ Set.Icc 0 tbar → t₁₂ ∈ Set.Icc 0 tbar →
          data.tariffRevenue t₂₁ t₁₂ = 0)) ∧
      (data.breakevenOutput = f * (σ - 1) / c ∧
        data.factoryPrice = σ * c / (σ - 1)) ∧
      (∀ (t₂₁ t₁₂ : ℝ) (e : EquilibriumData), data.IsEquilibrium t₂₁ t₁₂ e ↔
        t₂₁ ∈ Set.Icc 0 tbar ∧ t₁₂ ∈ Set.Icc 0 tbar ∧
        EquilibriumConditions L₁ L₂ σ μ data.factoryPrice data.breakevenOutput
          (data.tradeFactor t₂₁) (data.tradeFactor t₁₂) e) ∧
      ((∀ I G : ℝ, 0 ≤ I → 0 < G →
        data.indirectUtility I G = μ ^ μ * (1 - μ) ^ (1 - μ) * I * G ^ (-μ)) ∧
        (∀ e : EquilibriumData, data.welfare e =
          (data.indirectUtility L₁ e.priceIndex₁,
            data.indirectUtility L₂ e.priceIndex₂))) ∧
      (∀ t₂₁ t₁₂ : ℝ, data.IsParetoEfficient t₂₁ t₁₂ ↔
        t₂₁ ∈ Set.Icc 0 tbar ∧ t₁₂ ∈ Set.Icc 0 tbar ∧
        ∀ e : EquilibriumData, data.IsEquilibrium t₂₁ t₁₂ e →
          ∀ t₂₁' t₁₂' : ℝ, t₂₁' ∈ Set.Icc 0 tbar → t₁₂' ∈ Set.Icc 0 tbar →
            ∀ e' : EquilibriumData, data.IsEquilibrium t₂₁' t₁₂' e' →
              ¬ ((data.welfare e').1 ≥ (data.welfare e).1 ∧
                (data.welfare e').2 ≥ (data.welfare e).2 ∧
                ((data.welfare e').1 > (data.welfare e).1 ∨
                  (data.welfare e').2 > (data.welfare e).2))) }

end WantedExt.Economics.OssaTwoCountryTariffsWanted
