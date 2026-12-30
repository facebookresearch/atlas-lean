/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.ExpenditureDuality
public import Domains.Economics.Producer.CobbDouglasCost
public import Domains.Economics.Producer.CostFunction
public import Domains.Economics.Risk.ArrowPratt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Technique choice under uncertainty and equilibrium

Firms commit to input shares before observing a common vector of productivity shocks. Prices,
consumption, labor, intermediate inputs and gross outputs depend on the realization. The two
stages are `Economy.IsEquilibrium` and its statewise part `Economy.IsCompetitiveEquilibrium`.
The wage is one. In an input vector indexed by `Option ι`, `none` denotes labor and `some j`
denotes good `j`.

## References

* [A. Kopytov, B. Mishra, K. Nimark and M. Taschereau-Dumouchel, *Endogenous production networks
  under supply chain uncertainty* (Section 2, Assumption 1 and Definition 1)][kopytov2024endogenous]
-/

@[expose] public noncomputable section

namespace WantedExt.Economics.TechniqueChoiceUnderUncertainty

open MeasureTheory ProbabilityTheory MathlibExt.Economics.Producer MathlibExt.Economics.Risk
open scoped ContDiff

variable {ι : Type*} [Fintype ι]

/-- The techniques available at intermediate share cap $b$ are the vectors $a$ with
$0 \le a_j \le 1$ for every good and $\sum_j a_j \le b$.

Source: [Kopytov et al., *Endogenous production networks under supply chain uncertainty*
(Section 2, techniques)][kopytov2024endogenous]. -/
def techniques (b : ℝ) : Set (ι → ℝ) :=
  {a | (∀ j, a j ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ j, a j ≤ b}

/-- A finite economy with one firm per sector. Each cap $b_i$ satisfies $0 < 1-b_i < 1$.
On its technique set each $A_i$ is positive, smooth and strictly log-concave. The joint normal
log shocks have mean $\mu$ and positive definite covariance $\Sigma$. Household weights
$\beta_i$ are positive and sum to one, and relative risk aversion $\rho$ is at least one.

Source: [Kopytov et al., *Endogenous production networks under supply chain uncertainty*
(Section 2, Assumption 1, normal shocks and household preferences)][kopytov2024endogenous]. -/
structure Economy (ι : Type*) [Fintype ι] where
  /-- Sector-specific caps on the intermediate shares. -/
  cap : ι → ℝ
  laborShare : ∀ i, 1 - cap i ∈ Set.Ioo (0 : ℝ) 1
  /-- Productivity before the shock, as a function of the chosen technique. -/
  A : ι → (ι → ℝ) → ℝ
  A_pos : ∀ i, ∀ a ∈ techniques (cap i), 0 < A i a
  smooth : ∀ i, ContDiffOn ℝ ∞ (A i) (techniques (cap i))
  logConcave : ∀ i, StrictConcaveOn ℝ (techniques (cap i)) (Real.log ∘ A i)
  /-- Mean vector of log productivity shocks. -/
  μ : EuclideanSpace ℝ ι
  /-- Covariance of log productivity shocks. -/
  cov : Matrix ι ι ℝ
  cov_posDef : cov.PosDef
  /-- Household expenditure weights. -/
  β : ι → ℝ
  β_pos : ∀ i, 0 < β i
  sum_β : ∑ i, β i = 1
  /-- Coefficient of relative risk aversion. -/
  ρ : ℝ
  one_le_ρ : 1 ≤ ρ

namespace Economy

variable (E : Economy ι)

/-- With labor share $s = 1-\sum_j a_j$, sector $i$ produces
$e^{\varepsilon_i} A_i(a) \zeta(a) L^s \prod_j X_j^{a_j}$ from nonnegative quantities
$L$ of labor and $X_j$ of goods, where $\zeta(a) = (s^s \prod_j a_j^{a_j})^{-1}$.
A share of zero contributes a factor of one, including $0^0 = 1$.

Source: [Kopytov et al., *Endogenous production networks under supply chain uncertainty*
(Section 2, production function (1))][kopytov2024endogenous]. -/
def output (ε : EuclideanSpace ℝ ι) (i : ι) (a : ι → ℝ) (z : Option ι → ℝ) : ℝ :=
  let shares := Option.elim' (1 - ∑ j, a j) a
  let ζ := (cobbDouglas 1 shares shares)⁻¹
  cobbDouglas (Real.exp (ε i) * E.A i a * ζ) shares z

/-- Nonnegative labor and goods bundles producing at least one unit of good $i$ with technique
$a$ at shocks $\varepsilon$.

Source: [Kopytov et al., *Endogenous production networks under supply chain uncertainty*
(Section 2, unit costs (7)–(8))][kopytov2024endogenous]. -/
def unitInputs (ε : EuclideanSpace ℝ ι) (i : ι) (a : ι → ℝ) : Set (Option ι → ℝ) :=
  {z | 0 ≤ z ∧ 1 ≤ E.output ε i a z}

/-- Unit cost $K_i(a,p)$ is the infimum of $L + \sum_j p_j X_j$ over nonnegative inputs
producing at least one unit. The real infimum is zero for an empty or unbounded-below cost
set; equilibrium requires attainment of the minimum for each available technique.

Source: [Kopytov et al., *Endogenous production networks under supply chain uncertainty*
(Section 2, unit costs (7)–(8))][kopytov2024endogenous]. -/
def unitCost (ε : EuclideanSpace ℝ ι) (i : ι) (a p : ι → ℝ) : ℝ :=
  costFn (E.unitInputs ε i a) (Option.elim' 1 p)

/-- GDP at consumption $c$ is $Y = \prod_i (c_i/\beta_i)^{\beta_i}$.

Source: [Kopytov et al., *Endogenous production networks under supply chain uncertainty*
(Section 2, household preferences (3)–(6))][kopytov2024endogenous]. -/
def gdp (c : ι → ℝ) : ℝ := cobbDouglas 1 E.β (fun i => c i / E.β i)

/-- At positive prices and consumption the household discounts profits by
$\Lambda = u'(Y)/P$, with CRRA utility $u$, GDP $Y$ and price index $P = \prod_i p_i^{\beta_i}$.

Source: [Kopytov et al., *Endogenous production networks under supply chain uncertainty*
(Section 2, household preferences (3)–(6))][kopytov2024endogenous]. -/
def discountFactor (p c : ι → ℝ) : ℝ :=
  deriv (crraUtility E.ρ) (E.gdp c) / cobbDouglas 1 E.β p

/-- Competitive equilibrium at shocks $\varepsilon$ with the network $\alpha$ fixed. Prices
and outputs are positive. Each firm uses an available technique, all available techniques
have a least unit cost, and the firm's nonnegative labor and goods per unit attain the cost
of its technique. Its price equals this cost. The household maximizes CRRA utility of GDP
over positive bundles with $\sum_i p_i c_i \le 1$. Each output $q_i$ equals both production
and $c_i + \sum_j X_{ji}$, and total labor equals the household's unit endowment.

Source: [Kopytov et al., *Endogenous production networks under supply chain uncertainty*
(Section 2, Definition 1, conditions 2–5)][kopytov2024endogenous]. -/
def IsCompetitiveEquilibrium (α : Matrix ι ι ℝ) (ε : EuclideanSpace ℝ ι) (p c l : ι → ℝ)
    (X : Matrix ι ι ℝ) (q : ι → ℝ) : Prop :=
  let w := Option.elim' 1 p
  (∀ i, 0 < p i ∧ 0 < q i ∧ α i ∈ techniques (E.cap i) ∧
    (∀ a ∈ techniques (E.cap i),
      IsLeast ((fun z => w ⬝ᵥ z) '' E.unitInputs ε i a) (E.unitCost ε i a p)) ∧
    let z := Option.elim' (l i) (X i)
    let d := fun j => z j / q i
    d ∈ E.unitInputs ε i (α i) ∧ w ⬝ᵥ d = E.unitCost ε i (α i) p ∧
    p i = E.unitCost ε i (α i) p ∧ c i + ∑ j, X j i = q i ∧
    q i = E.output ε i (α i) z) ∧
  Economics.Consumer.IsMarshallianDemand (crraUtility E.ρ ∘ E.gdp) {y | ∀ i, 0 < y i} p 1 c ∧
  ∑ i, l i = 1

/-- **Technique choice under uncertainty and equilibrium.** In a finite economy with positive,
smooth, strictly log-concave technique productivities, firms choose the rows of $\alpha$ before
$\varepsilon \sim \mathcal N(\mu,\Sigma)$, with $\Sigma$ positive definite. The price, consumption,
labor, intermediate input and output schedules are measurable and form a competitive equilibrium
at every realization: the unit-cost, household, pricing and clearing conditions hold with wage
one. The household has positive weights summing to one and utility $u(Y) = \log Y$ at $\rho=1$,
$u(Y) = Y^{1-\rho}/(1-\rho)$ at $\rho>1$, on positive GDP.

For each sector $i$, its row maximizes $\mathbb E[\Lambda Q_i (P_i - K_i(a,P))]$ over
$a \in [0,1]^n$ with $\sum_j a_j \le b_i$, where $0 < 1-b_i < 1$. Each discounted profit is
integrable; the firm's comparison holds prices, output and the household discount factor fixed.

Source: A. Kopytov, B. Mishra, K. Nimark and M. Taschereau-Dumouchel, "Endogenous production
networks under supply chain uncertainty", *Econometrica* 92(5):1621–1659, 2024,
<https://doi.org/10.3982/ECTA20629>: Section 2 (techniques and the production function (1),
Assumption 1, normal shocks, household preferences (3)–(6), unit costs (7)–(8), technique choice
(9), unit-cost pricing (10) and Definition 1). -/
def IsEquilibrium [DecidableEq ι] (α : Matrix ι ι ℝ) (P C L : EuclideanSpace ℝ ι → ι → ℝ)
    (X : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Q : EuclideanSpace ℝ ι → ι → ℝ) : Prop :=
  let ν := multivariateGaussian E.μ E.cov
  let profit := fun i a ε =>
    E.discountFactor (P ε) (C ε) * Q ε i * (P ε i - E.unitCost ε i a (P ε))
  Measurable P ∧ Measurable C ∧ Measurable L ∧ Measurable X ∧ Measurable Q ∧
    (∀ ε, E.IsCompetitiveEquilibrium α ε (P ε) (C ε) (L ε) (X ε) (Q ε)) ∧
    ∀ i, ∀ a ∈ techniques (E.cap i), Integrable (profit i a) ν ∧
      (∫ ε, profit i a ε ∂ν) ≤ ∫ ε, profit i (α i) ε ∂ν

end Economy

end WantedExt.Economics.TechniqueChoiceUnderUncertainty
