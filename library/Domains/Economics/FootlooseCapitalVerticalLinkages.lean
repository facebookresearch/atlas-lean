/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.KrugmanCorePeriphery

/-!
# Footloose-capital model with vertical linkages

In the footloose-capital model with vertical linkages, two regions share one unit of mobile
capital, each unit of which is a manufacturing firm, and immobile unskilled workers. Firms use
manufactures as intermediate inputs, so a firm's costs fall with the local manufacturing price
index, and capital moves towards the region that rewards it more. For a given share of the capital
in the first region, an instantaneous equilibrium solves six equations for the regions'
price-index terms, capital rewards and spending on manufactures, and an interior steady state is a
share strictly between $0$ and $1$ at which some instantaneous equilibrium rewards capital equally
in both regions.

## Main definitions

* `modelData μ σ T γ α`: the model's data for the expenditure share `μ`, the elasticity of
  substitution `σ`, the iceberg cost `T`, the speed `γ` at which capital moves and the share `α`
  of intermediate inputs, any real numbers.

## Implementation notes

The preferences are those of `Domains.Economics.KrugmanCorePeriphery.modelData`, which takes any
real parameters, and not those of
`WantedExt.Economics.KrugmanCorePeripheryWanted.krugmanCorePeripheryModel`, whose hypotheses
include a positive migration speed that this model does not assume; so the Lean records no
dependency on the latter, the declaration that the page of Krugman's core–periphery model links.

The instantaneous equilibrium is its six equations: no firm's or consumer's problem is solved. An
interior steady state is a share at which some instantaneous equilibrium rewards capital equally,
as the set of equal-wage shares of Krugman's core–periphery model is. The natural variables are
given at every share and every tuple of the equilibrium's variables; they are meant at shares in
$(0, 1)$, where they divide by no zero for positive variables.

## References

* [F. Robert-Nicoud, *The structure of simple 'New Economic Geography' models (or, On identical
  twins)* (Appendix 2.1, pp. 233–234, (59)–(63)) (not read; unverified)][robertnicoud2005structure]
-/

@[expose] public noncomputable section

open Set

namespace Domains.Economics.FootlooseCapitalVerticalLinkages

-- The variables of an instantaneous equilibrium: the two regions' price-index terms `D₁, D₂`,
-- capital rewards `w₁, w₂` and spending on manufactures `E₁, E₂`. It has no docstring, and so no
-- page of its own: the docstring of `modelData` states it.
@[nolint docBlame]
structure InstantaneousData where
  D₁ : ℝ
  D₂ : ℝ
  w₁ : ℝ
  w₂ : ℝ
  E₁ : ℝ
  E₂ : ℝ

-- The fields of `InstantaneousData` have no docstrings either, for the same reason.
attribute [nolint docBlame] InstantaneousData.D₁ InstantaneousData.D₂ InstantaneousData.w₁
  InstantaneousData.w₂ InstantaneousData.E₁ InstantaneousData.E₂

-- The data of the model: its preferences, trade freeness, factors, technology, equilibrium
-- conditions, the motion of capital, interior steady states and natural variables and
-- parameters. The docstring of `modelData` states them.
@[nolint docBlame]
structure ModelData where
  utility : ℝ → ℝ → ℝ
  compositeConsumption : ℝ → (ℝ → ℝ) → ℝ
  freeness : ℝ
  capital : ℝ
  firms : ℝ → ℝ × ℝ
  capitalOwnership : ℝ × ℝ
  unskilledLabor : ℝ
  unskilledPopulation : ℝ × ℝ
  unskilledWage : ℝ × ℝ
  marginalInput : ℝ
  intermediateShare : ℝ
  manufacturingCost : ℝ → ℝ → ℝ → ℝ → ℝ
  IsInstantaneous : ℝ → InstantaneousData → Prop
  migration : ℝ → InstantaneousData → ℝ
  interiorSteadyStates : Set ℝ
  naturalVariables : ℝ → InstantaneousData → ℝ × ℝ × ℝ × ℝ
  naturalParameters : ℝ × ℝ

-- The fields of `ModelData` have no docstrings either, for the same reason.
attribute [nolint docBlame] ModelData.utility ModelData.compositeConsumption ModelData.freeness
  ModelData.capital ModelData.firms ModelData.capitalOwnership ModelData.unskilledLabor
  ModelData.unskilledPopulation ModelData.unskilledWage ModelData.marginalInput
  ModelData.intermediateShare ModelData.manufacturingCost ModelData.IsInstantaneous
  ModelData.migration ModelData.interiorSteadyStates ModelData.naturalVariables
  ModelData.naturalParameters

/-- **Footloose-capital model with vertical linkages.** Let $\mu$, $\sigma$, $T$, $\gamma$ and
$\alpha$ be real numbers: the expenditure share of manufactures, the elasticity of substitution
between varieties, the iceberg trade cost, the speed at which capital moves and the share of
intermediate inputs. Write $\phi = T^{1-\sigma}$ for the freeness of trade and $r = 1 - 1/\sigma$.
The data of the two-region footloose-capital model with vertical linkages with these parameters
are the following. All powers are real powers, with $x^y = |x|^y \cos(\pi y)$ for $x < 0$,
$0^0 = 1$ and $0^y = 0$ for $y \ne 0$, and a quotient by $0$ is read as $0$.

- The preferences are those of Krugman's core–periphery model with the same parameters
  (`Domains.Economics.KrugmanCorePeriphery.modelData`): a consumer of the quantity $C_A$ of the
  agricultural good and the quantity $C_M$ of the composite manufactured good has utility
  $C_A^{1-\mu} C_M^{\mu}$, and the composite consumption of a consumption profile $c$ over the
  varieties $i$ from $0$ to $n$ is $\left(\int_0^n c(i)^{r}\, di\right)^{1/r}$.
- There is one unit of mobile capital, and each unit of it is one firm: when a share $\lambda$ of
  the capital is used in region $1$, the regions have $\lambda$ and $1 - \lambda$ firms. Each region
  owns half of the capital.
- There are $L_U = ((1 - \alpha)\sigma + \alpha - \mu)/\mu$ immobile unskilled workers, half of
  them in each region, with wage $1$ in both regions.
- A firm that pays the capital reward $w$ and produces $x$, where the unskilled wage is $w_U$ and
  the local manufacturing price index is $G$, has cost $w + r\, w_U^{1-\alpha} G^{\alpha} x$.
- An instantaneous equilibrium at a share $\lambda$ consists of numbers $D_1, D_2$, which stand for
  $G_1^{1-\sigma}$ and $G_2^{1-\sigma}$ with $G_j$ the price index of region $j$, capital rewards
  $w_1, w_2$ and spending on manufactures $E_1, E_2$, such that $\lambda \in [0, 1]$, the six
  numbers are positive and, with $\bar w = \lambda w_1 + (1 - \lambda) w_2$,
  $E_1 = \mu (L_U + \bar w)/2 + \alpha(\sigma - 1)\lambda w_1$,
  $E_2 = \mu (L_U + \bar w)/2 + \alpha(\sigma - 1)(1 - \lambda) w_2$,
  $D_1 = \lambda D_1^{\alpha} + \phi(1 - \lambda) D_2^{\alpha}$,
  $D_2 = \phi\lambda D_1^{\alpha} + (1 - \lambda) D_2^{\alpha}$,
  $\sigma w_1 = D_1^{\alpha} (E_1/D_1 + \phi E_2/D_2)$ and
  $\sigma w_2 = D_2^{\alpha} (\phi E_1/D_1 + E_2/D_2)$.
- At a share $\lambda$, capital moves at the rate $\gamma\lambda(1 - \lambda)(w_1 - w_2)$. The
  interior steady states are the shares $\lambda \in (0, 1)$ at which some instantaneous
  equilibrium has $w_1 = w_2$.
- At a share $\lambda \in (0, 1)$, the natural variables of an instantaneous equilibrium are
  $\eta = \lambda w_1/((1 - \lambda) w_2)$, $Y = E_1/E_2$, $\Delta = D_1/D_2$ and $q = w_1/w_2$, and
  the natural parameters are $\theta_{VL} = \alpha$ and
  $x_{VL} = (\sigma - \alpha(\sigma - 1))/(\sigma + \alpha(\sigma - 1))$.

For $0 < \mu < 1 < \sigma$, $T > 1$ and $0 < \alpha < 1$ these are the data of the model; the
definition takes any real parameters.

Source: introduced here, citing [F. Robert-Nicoud, *The structure of simple 'New Economic
Geography' models (or, On identical twins)* (Appendix 2.1, pp. 233–234, (59)–(63)) (not read;
unverified)][robertnicoud2005structure]. -/
def modelData (μ σ T γ α : ℝ) : ModelData :=
  let φ : ℝ := T ^ (1 - σ)
  let L_U : ℝ := ((1 - α) * σ + α - μ) / μ
  let inst : ℝ → InstantaneousData → Prop := fun lam e =>
    lam ∈ Icc 0 1 ∧
    0 < e.D₁ ∧ 0 < e.D₂ ∧ 0 < e.w₁ ∧ 0 < e.w₂ ∧ 0 < e.E₁ ∧ 0 < e.E₂ ∧
    e.E₁ = μ * (L_U + (lam * e.w₁ + (1 - lam) * e.w₂)) / 2 + α * (σ - 1) * lam * e.w₁ ∧
    e.E₂ = μ * (L_U + (lam * e.w₁ + (1 - lam) * e.w₂)) / 2 +
      α * (σ - 1) * (1 - lam) * e.w₂ ∧
    e.D₁ = lam * e.D₁ ^ α + φ * (1 - lam) * e.D₂ ^ α ∧
    e.D₂ = φ * lam * e.D₁ ^ α + (1 - lam) * e.D₂ ^ α ∧
    σ * e.w₁ = e.D₁ ^ α * (e.E₁ / e.D₁ + φ * (e.E₂ / e.D₂)) ∧
    σ * e.w₂ = e.D₂ ^ α * (φ * (e.E₁ / e.D₁) + e.E₂ / e.D₂)
  { utility := (Domains.Economics.KrugmanCorePeriphery.modelData μ σ T γ).utility
    compositeConsumption :=
      (Domains.Economics.KrugmanCorePeriphery.modelData μ σ T γ).compositeConsumption
    freeness := φ
    capital := 1
    firms := fun lam => (lam, 1 - lam)
    capitalOwnership := (1 / 2, 1 / 2)
    unskilledLabor := L_U
    unskilledPopulation := (L_U / 2, L_U / 2)
    unskilledWage := (1, 1)
    marginalInput := 1 - 1 / σ
    intermediateShare := α
    manufacturingCost := fun w wU G x => w + (1 - 1 / σ) * wU ^ (1 - α) * G ^ α * x
    IsInstantaneous := inst
    migration := fun lam e => γ * lam * (1 - lam) * (e.w₁ - e.w₂)
    interiorSteadyStates := {lam | lam ∈ Ioo 0 1 ∧ ∃ e, inst lam e ∧ e.w₁ = e.w₂}
    naturalVariables := fun lam e =>
      (lam * e.w₁ / ((1 - lam) * e.w₂), e.E₁ / e.E₂, e.D₁ / e.D₂, e.w₁ / e.w₂)
    naturalParameters := (α, (σ - α * (σ - 1)) / (σ + α * (σ - 1))) }

end Domains.Economics.FootlooseCapitalVerticalLinkages
