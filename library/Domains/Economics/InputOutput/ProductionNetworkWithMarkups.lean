/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.ExpenditureDuality
public import Domains.Economics.InputOutput.Leontief
public import Domains.Economics.Producer.CostFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Production networks with markups

A finite economy has producers, primary factors in inelastic supply, a constant-returns final
use aggregator, constant-returns input requirements, Hicks-neutral productivities and exogenous
markups. A competitive equilibrium combines producer cost minimization and markup pricing,
household final-demand maximization with profits rebated, and goods and factor market clearing.

At an equilibrium, primary factors are represented as additional producers with no inputs. This
gives revenue- and cost-based input-output matrices, their Leontief inverses, final-expenditure
shares, and revenue- and cost-based Domar weights. The cost-based matrix uses the elasticity of
unit cost with respect to log input prices. `HasProductionNetworkAccounting` records positivity,
invertibility, and Shephard's equality as a differentiability assumption; it does not assume the
markup and Domar identities that the source derives.

## Main definitions

* `Economy`: the final-demand aggregator, technologies, productivities, markups and factor supply.
* `Economy.IsCompetitiveEquilibrium`: cost minimization, final demand and market clearing.
* `revenueInputOutput`, `costInputOutput` and their Leontief inverses.
* `revenueDomarWeight`, `costDomarWeight` and `IsRevenueBalanced`.
* `Economy.HasProductionNetworkAccounting`: regularity and Shephard's equality at an equilibrium.

## References

* D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium",
  *The Quarterly Journal of Economics* 135(1):105–163, 2020,
  https://doi.org/10.1093/qje/qjz030. Sections 2.1–2.2 and equation (1), read in NBER
  Working Paper 24007, revised October 2020, pp. 8–13.
-/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace Domains.Economics.InputOutput.ProductionNetworkWithMarkups

/-- **Production-network economy with markups.** Producers in the finite type $I$ use goods and
primary factors in $F$. Final uses are aggregated by a constant-returns function $D$. Producer
$i$ has constant-returns input requirements, a positive Hicks-neutral productivity $A_i$, and a
positive exogenous markup $\mu_i$. Factor $f$ has an inelastic nonnegative supply $L_f$.

`inputRequirement i y` is the set of input bundles that can produce $y$ units before the
Hicks-neutral productivity is applied. Requirements are attainable at unit output, scale exactly
with nonnegative output, and contain only nonnegative bundles at nonnegative targets.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Sections 2.1–2.2, WP pp. 8–13. -/
structure Economy (I F : Type*) [Fintype I] [Fintype F] where
  /-- The constant-returns aggregator of final uses. -/
  finalDemand : (I → ℝ) → ℝ
  finalDemand_crs : ∀ c, 0 ≤ c → ∀ t, 0 ≤ t → finalDemand (t • c) = t * finalDemand c
  /-- Input bundles required for a target output before Hicks-neutral productivity. -/
  inputRequirement : I → ℝ → Set (Sum I F → ℝ)
  inputRequirement_crs : ∀ i y t, 0 ≤ y → 0 ≤ t →
    inputRequirement i (t * y) = (fun z => t • z) '' inputRequirement i y
  unitRequirement_nonempty : ∀ i, (inputRequirement i 1).Nonempty
  inputRequirement_nonneg : ∀ i y, 0 ≤ y → ∀ z, z ∈ inputRequirement i y → 0 ≤ z
  /-- Hicks-neutral productivity. -/
  productivity : I → ℝ
  productivity_pos : ∀ i, 0 < productivity i
  /-- The exogenous markup over marginal cost. -/
  markup : I → ℝ
  markup_pos : ∀ i, 0 < markup i
  /-- Inelastic supplies of primary factors. -/
  factorSupply : F → ℝ
  factorSupply_nonneg : ∀ f, 0 ≤ factorSupply f

namespace Economy

variable {I F : Type*} [Fintype I] [Fintype F] (E : Economy I F)

/-- Prices of goods and factors as one vector, treating factors as endowment producers.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, "Input-Output Matrices", WP pp. 10–11. -/
def extendedPrice (p : I → ℝ) (w : F → ℝ) : Sum I F → ℝ := Sum.elim p w

/-- Producer $i$'s goods and factor inputs as one bundle.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.1, "General Equilibrium", WP p. 9. -/
def inputBundle (X : Matrix I I ℝ) (l : I → F → ℝ) (i : I) : Sum I F → ℝ :=
  Sum.elim (X i) (l i)

/-- Producer $i$'s unit cost $C_i(q)$ at the combined input-price vector $q$.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.1, "Producers", WP pp. 8–9. This uses the repository's
`MathlibExt.Economics.Producer.costFn`. -/
def unitCost (i : I) (q : Sum I F → ℝ) : ℝ :=
  MathlibExt.Economics.Producer.costFn (E.inputRequirement i 1) q

/-- Producer $i$'s expenditure on its chosen goods and factor inputs.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Sections 2.1–2.2, WP pp. 8–11. -/
def inputCost (p : I → ℝ) (w : F → ℝ) (X : Matrix I I ℝ) (l : I → F → ℝ)
    (i : I) : ℝ :=
  extendedPrice p w ⬝ᵥ inputBundle X l i

/-- Producer $i$ minimizes the cost of producing $y_i$ at productivity $A_i$: its chosen input
bundle can produce $y_i/A_i$ before productivity, and no feasible bundle for that target costs
less at the given goods and factor prices.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.1, "Producers" and "General Equilibrium", WP pp. 8–9. -/
def IsCostMinimizing (p : I → ℝ) (w : F → ℝ) (y : I → ℝ)
    (X : Matrix I I ℝ) (l : I → F → ℝ) (i : I) : Prop :=
  let q := extendedPrice p w
  let z := inputBundle X l i
  let V := E.inputRequirement i (y i / E.productivity i)
  z ∈ V ∧ ∀ z' ∈ V, q ⬝ᵥ z ≤ q ⬝ᵥ z'

/-- Producer $i$'s profit, rebated to the household, is
$\pi_i=(1-1/\mu_i)p_i y_i$.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.1, WP pp. 8–9. -/
def profit (p y : I → ℝ) (i : I) : ℝ :=
  (1 - 1 / E.markup i) * p i * y i

/-- Household income is factor income plus the producers' lump-sum-rebated profits.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.1, "Final Demand", WP p. 9. -/
def householdIncome (p : I → ℝ) (w : F → ℝ) (y : I → ℝ) : ℝ :=
  ∑ f, w f * E.factorSupply f + ∑ i, E.profit p y i

/-- **Competitive equilibrium with markups.** Prices and wages are positive; consumption,
outputs, and all inputs are nonnegative. Every producer minimizes cost and charges its exogenous
markup over marginal cost, $p_i=\mu_i C_i(p,w)/A_i$. Final demand maximizes $D$ over
nonnegative bundles subject to the household budget, exhausts that budget, and receives factor
income and profits. Goods and factor markets clear.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.1, "General Equilibrium", WP p. 9. -/
def IsCompetitiveEquilibrium (p : I → ℝ) (w : F → ℝ) (c y : I → ℝ)
    (X : Matrix I I ℝ) (l : I → F → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧
    (∀ f, 0 < w f) ∧
    (∀ i, 0 ≤ c i ∧ 0 ≤ y i) ∧
    (∀ i j, 0 ≤ X i j) ∧
    (∀ i f, 0 ≤ l i f) ∧
    (∀ i, E.IsCostMinimizing p w y X l i ∧
      p i = E.markup i * E.unitCost i (extendedPrice p w) / E.productivity i) ∧
    Economics.Consumer.IsMarshallianDemand E.finalDemand
      {c' | ∀ i, 0 ≤ c' i} p (E.householdIncome p w y) c ∧
    p ⬝ᵥ c = E.householdIncome p w y ∧
    (∀ i, y i = c i + ∑ j, X j i) ∧
    ∀ f, E.factorSupply f = ∑ i, l i f

end Economy

variable {I F : Type*} [Fintype I] [Fintype F]

/-- Nominal GDP, the total final expenditure $\sum_i p_i c_i$.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, "Final Expenditure Shares", WP p. 11. -/
def nominalGDP (p c : I → ℝ) : ℝ := p ⬝ᵥ c

/-- Final-expenditure shares on the extended producer type: $b_i=p_i c_i/\mathrm{GDP}$ for goods
and zero for factors. Lean's division gives zero when nominal GDP is zero; the accounting
predicate requires it to be positive.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, "Final Expenditure Shares", WP p. 11. -/
def finalExpenditureShare (p c : I → ℝ) : Sum I F → ℝ
  | .inl i => p i * c i / nominalGDP p c
  | .inr _ => 0

/-- The revenue-based input-output matrix
$\Omega_{ij}=q_j x_{ij}/(q_i y_i)$, with primary factors represented as endowment producers whose
rows are zero. Lean's division gives zero at zero revenue; the accounting predicate requires each
goods producer's revenue to be positive.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, "Input-Output Matrices", WP pp. 10–11. -/
def revenueInputOutput (p : I → ℝ) (w : F → ℝ) (y : I → ℝ)
    (X : Matrix I I ℝ) (l : I → F → ℝ) : Matrix (Sum I F) (Sum I F) ℝ
  | .inl i, j =>
      Economy.extendedPrice p w j * Economy.inputBundle X l i j / (p i * y i)
  | .inr _, _ => 0

/-- Vary one positive input price by one unit of log price: coordinate $j$ is multiplied by
$e^t$, while all other coordinates are fixed.

Source: introduced here to formalize the log-price derivative in Baqaee and Farhi,
NBER WP 24007, rev. October 2020, Section 2.2, "Input-Output Matrices", WP p. 11. -/
def logPricePath {κ : Type*} [DecidableEq κ] (q : κ → ℝ) (j : κ) (t : ℝ) : κ → ℝ :=
  Function.update q j (Real.exp t * q j)

/-- The elasticity $\partial\log C/\partial\log q_j$, represented as the derivative at zero after
multiplying price coordinate $j$ by $e^t$.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, "Input-Output Matrices", WP p. 11. -/
def logPriceElasticity {κ : Type*} [DecidableEq κ]
    (C : (κ → ℝ) → ℝ) (q : κ → ℝ) (j : κ) : ℝ :=
  deriv (fun t => Real.log (C (logPricePath q j t))) (0 : ℝ)

/-- The cost-based input-output matrix $\widetilde\Omega$: goods-producer row $i$ contains the
log-price elasticities of its unit cost, and factor rows are zero.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, "Input-Output Matrices", WP p. 11. -/
def costInputOutput [DecidableEq I] [DecidableEq F] (E : Economy I F)
    (p : I → ℝ) (w : F → ℝ) : Matrix (Sum I F) (Sum I F) ℝ
  | .inl i, j => logPriceElasticity (E.unitCost i) (Economy.extendedPrice p w) j
  | .inr _, _ => 0

/-- Markups on the extended producer type: goods producers have their exogenous markups and
primary factors, treated as endowment producers, have markup one.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, WP pp. 10–11. -/
def extendedMarkup (E : Economy I F) : Sum I F → ℝ
  | .inl i => E.markup i
  | .inr _ => 1

/-- The revenue-based Leontief inverse $\Psi=(I-\Omega)^{-1}$. Matrix inversion is total in
Lean; the accounting predicate requires $I-\Omega$ to be a unit.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, "Leontief Inverse Matrices", WP p. 12. -/
def revenueLeontiefInverse [DecidableEq I] [DecidableEq F]
    (p : I → ℝ) (w : F → ℝ) (y : I → ℝ) (X : Matrix I I ℝ) (l : I → F → ℝ) :
    Matrix (Sum I F) (Sum I F) ℝ :=
  (1 - revenueInputOutput p w y X l)⁻¹

/-- The cost-based Leontief inverse $\widetilde\Psi=(I-\widetilde\Omega)^{-1}$. Matrix inversion
is total in Lean; the accounting predicate requires $I-\widetilde\Omega$ to be a unit.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, "Leontief Inverse Matrices", WP p. 12. -/
def costLeontiefInverse [DecidableEq I] [DecidableEq F] (E : Economy I F)
    (p : I → ℝ) (w : F → ℝ) : Matrix (Sum I F) (Sum I F) ℝ :=
  (1 - costInputOutput E p w)⁻¹

/-- Revenue-based Domar weights: a goods producer's sales and a factor producer's income,
each divided by nominal GDP.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, "Domar Weights", WP p. 12; factor income-share remark, WP p. 13. -/
def revenueDomarWeight (E : Economy I F) (p : I → ℝ) (w : F → ℝ)
    (c y : I → ℝ) : Sum I F → ℝ
  | .inl i => p i * y i / nominalGDP p c
  | .inr f => w f * E.factorSupply f / nominalGDP p c

/-- The source's direct revenue accounting identity as the repository's Leontief balance
condition: revenue-based Domar weights equal intermediate-demand shares plus final-expenditure
shares. Because `revenueInputOutput` indexes buyers by rows and suppliers by columns, the
Leontief matrix here is its transpose.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, "Domar Weights", accounting identity and equation (1), WP p. 12. -/
def IsRevenueBalanced (E : Economy I F) (p : I → ℝ) (w : F → ℝ) (c y : I → ℝ)
    (X : Matrix I I ℝ) (l : I → F → ℝ) : Prop :=
  MathlibExt.Economics.InputOutput.IsGrossOutput (revenueInputOutput p w y X l)ᵀ
    (finalExpenditureShare p c) (revenueDomarWeight E p w c y)

/-- Cost-based Domar weights $\widetilde\lambda^{\mathsf T}=b^{\mathsf T}\widetilde\Psi$.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Section 2.2, "Domar Weights", WP p. 12. -/
def costDomarWeight [DecidableEq I] [DecidableEq F] (E : Economy I F)
    (p : I → ℝ) (w : F → ℝ) (c : I → ℝ) : Sum I F → ℝ :=
  Matrix.vecMul (finalExpenditureShare p c) (costLeontiefInverse E p w)

/-- **Regular accounting conditions for a production network with markups.** The displayed
equilibrium has positive nominal GDP, goods revenues and input costs; both revenue- and cost-based
Leontief matrices are invertible; and Shephard's equality identifies each cost elasticity with the
chosen input's share of total cost. The equality is an explicit differentiability assumption.

The source derives, rather than assumes, the revenue balance, the relation
$\widetilde\Omega=\operatorname{diag}(\mu)\Omega$, and the identity
$\lambda^{\mathsf T}=b^{\mathsf T}\Psi$. Those identities are therefore not conjuncts of this
predicate. Cost-based Domar weights remain defined by
$\widetilde\lambda^{\mathsf T}=b^{\mathsf T}\widetilde\Psi$; a factor's revenue-based weight is
its income share in GDP.

Input- and factor-specific tax wedges can be represented by adding goods producers with linear
technologies and the corresponding markups. Factors themselves are already the additional
endowment producers with no inputs.

Source: Baqaee and Farhi, NBER WP 24007, rev. October 2020,
Sections 2.1–2.2, WP pp. 8–13. -/
def Economy.HasProductionNetworkAccounting [DecidableEq I] [DecidableEq F]
    (E : Economy I F) (p : I → ℝ) (w : F → ℝ) (c y : I → ℝ)
    (X : Matrix I I ℝ) (l : I → F → ℝ) : Prop :=
  let q := Economy.extendedPrice p w
  let Ω := revenueInputOutput p w y X l
  let Ωc := costInputOutput E p w
  E.IsCompetitiveEquilibrium p w c y X l ∧
    0 < nominalGDP p c ∧
    (∀ i, 0 < p i * y i ∧ 0 < Economy.inputCost p w X l i) ∧
    (∀ i j, Ωc (.inl i) j =
      q j * Economy.inputBundle X l i j / Economy.inputCost p w X l i) ∧
    IsUnit (1 - Ω) ∧
    IsUnit (1 - Ωc)

end Domains.Economics.InputOutput.ProductionNetworkWithMarkups
