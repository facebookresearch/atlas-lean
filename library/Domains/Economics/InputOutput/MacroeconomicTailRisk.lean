/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Domains.Economics.Consumer.ExpenditureDuality
public import Domains.Economics.Producer.CobbDouglasCost

/-!
# Macroeconomic tail risks of a multisector economy

An economy has `n` competitive sectors with Cobb–Douglas technologies
`xᵢ = Ξᵢ ζᵢ lᵢ^{1-μ} (∏ⱼ xᵢⱼ^{aᵢⱼ})^μ`, i.i.d. log productivity shocks `εᵢ = log Ξᵢ` that are
symmetric about `0` with full support and standard deviation `1`, and a household with utility
`∑ᵢ βᵢ log cᵢ` that supplies one unit of labor. Aggregate output `y = log(GDP)` is the logarithm
of equilibrium value added, with prices normalized by `∏ᵢ pᵢ^{βᵢ} = 1`, and its tail ratio
`R(τ) = log Pr(y < -τσ) / log Φ(-τ)` compares the probability of a `τ`-standard-deviation decline
with the normal one. The economy exhibits macroeconomic tail risks when `R(τ) → 0` as `τ → ∞`,
and a sequence of economies does when `R_n(c√n) → 0` for every `c > 0`.

## Main definitions

* `Domains.Economics.InputOutput.MacroeconomicTailRisk.Economy`: the economy.
* `Domains.Economics.InputOutput.MacroeconomicTailRisk.Economy.IsCompetitiveEquilibrium`.
* `Domains.Economics.InputOutput.MacroeconomicTailRisk.Economy.IsAggregateOutput`: `y` is log GDP.
* `Domains.Economics.InputOutput.MacroeconomicTailRisk.outputTailRatio`: the tail ratio `R(τ)`.
* `Domains.Economics.InputOutput.MacroeconomicTailRisk.Economy.ExhibitsTailRisks` and
  `Domains.Economics.InputOutput.MacroeconomicTailRisk.SequenceExhibitsTailRisks`.

## Implementation notes

The source defines `y` through "the" competitive equilibrium. `IsAggregateOutput E y` says that
at every shock vector `y` is the log value added of some competitive equilibrium with normalized
prices, and the tail-risk properties quantify over all such `y`. The source's Proposition 1, not
stated here, shows that normalized equilibrium value added is `exp (∑ᵢ vᵢ εᵢ)` with the Domar
weights `vᵢ`, so that exactly one such `y` exists. The household's utility `∑ᵢ βᵢ log cᵢ` is
represented by the Cobb–Douglas function `∏ᵢ cᵢ^{βᵢ}`, which orders bundles in the same way and
is `0` when some `cᵢ = 0`, where `∑ᵢ βᵢ log cᵢ = -∞`. A sequence of economies is indexed by
`n : ℕ` with `n + 1` sectors, since an economy has at least one sector (`∑ᵢ βᵢ = 1`).

## References

* D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail
  risks", *American Economic Review* 107(1) (2017), 54–108: Section I (the economy, footnote 9 and
  Proposition 1), Appendix A (proof of Proposition 1, the price normalization), Section II.A
  (equation (4) and Definitions 1–2) and Section II.B (Definition 3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Domains.Economics.InputOutput.MacroeconomicTailRisk

/-- **Multisector economy with Cobb–Douglas technologies and i.i.d. sectoral shocks.** An economy
with a finite set of sectors has a share $\mu \in [0, 1)$ of intermediate goods in production, an
input–output matrix $A = (a_{ij})$ with $a_{ij} \ge 0$ and $\sum_j a_{ij} = 1$ for every $i$,
preference shares $\beta_i > 0$ with $\sum_i \beta_i = 1$, and the common law $F$ of the log
productivity shocks $\epsilon_i = \log \Xi_i$, which are independent across sectors, symmetric
about $0$ ($F$ is invariant under $x \mapsto -x$), with full support on $\mathbb{R}$ (every
nonempty open interval has positive $F$-probability) and with finite standard deviation equal to
$1$. Sector $i$ produces $x_i = \Xi_i \zeta_i l_i^{1-\mu} \bigl(\prod_j x_{ij}^{a_{ij}}\bigr)^{\mu}$
from labor $l_i$ and quantities $x_{ij}$ of the goods $j$, and a representative household supplies
one unit of labor inelastically and has utility $\sum_i \beta_i \log c_i$.

Source: introduced here, for the economy of D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi,
"Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1) (2017),
54–108, Section I, equation (1) and the assumptions that follow it. -/
structure Economy (ι : Type*) [Fintype ι] where
  /-- The share `μ` of intermediate goods in production. -/
  μ : ℝ
  μ_nonneg : 0 ≤ μ
  μ_lt_one : μ < 1
  /-- The input–output matrix `A`. -/
  A : Matrix ι ι ℝ
  A_nonneg : ∀ i j, 0 ≤ A i j
  rowSum_eq_one : ∀ i, ∑ j, A i j = 1
  /-- The household's preference shares `β`. -/
  β : ι → ℝ
  β_pos : ∀ i, 0 < β i
  sum_β : ∑ i, β i = 1
  /-- The common law `F` of the log shocks. -/
  F : Measure ℝ
  isProbabilityMeasure_F : IsProbabilityMeasure F
  map_neg_F : F.map Neg.neg = F
  pos_Ioo : ∀ a b : ℝ, a < b → 0 < F (Set.Ioo a b)
  memLp_two : MemLp id 2 F
  variance_eq_one : variance id F = 1

namespace Economy

variable {ι : Type*} [Fintype ι] (E : Economy ι)

-- The law `F` is a probability measure.
instance instIsProbabilityMeasureF : IsProbabilityMeasure E.F := E.isProbabilityMeasure_F

/-- **Joint law of the sectoral shocks.** The log productivity shocks $\epsilon_i$ are independent
and identically distributed with law $F$: the vector $\epsilon = (\epsilon_i)_i$ has the product
law $F^{\otimes n}$.

Source: introduced here, for the shocks of D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi,
"Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1) (2017),
54–108, Section I, which are stated there to be i.i.d. across sectors with common CDF $F$. -/
noncomputable def shockLaw : Measure (ι → ℝ) := Measure.pi fun _ => E.F

/-- **Normalization constant of a sector's technology.** For sector $i$,
$\zeta_i = (1-\mu)^{-(1-\mu)} \prod_j (\mu a_{ij})^{-\mu a_{ij}}$, with real powers and
$0^0 = 1$.

Source: D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic
tail risks", *American Economic Review* 107(1) (2017), 54–108, Section I, footnote 9. -/
noncomputable def normalization (i : ι) : ℝ :=
  (1 - E.μ) ^ (-(1 - E.μ)) * ∏ j, (E.μ * E.A i j) ^ (-(E.μ * E.A i j))

/-- **Output of a sector.** At the log shocks $\epsilon$, sector $i$ produces
$\Xi_i \zeta_i l^{1-\mu} \bigl(\prod_j y_j^{a_{ij}}\bigr)^{\mu}$ from labor $l$ and input
quantities $y_j$, where $\Xi_i = e^{\epsilon_i}$ and $\zeta_i$ is the normalization constant (real
powers).

Source: D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic
tail risks", *American Economic Review* 107(1) (2017), 54–108, Section I, equation (1). -/
noncomputable def output (ε : ι → ℝ) (i : ι) (l : ℝ) (y : ι → ℝ) : ℝ :=
  Real.exp (ε i) * E.normalization i * l ^ (1 - E.μ) * (∏ j, y j ^ E.A i j) ^ E.μ

/-- **Profit of a sector.** At prices $p$ and wage $w$, sector $i$'s profit from labor $l$ and
input quantities $y_j$ is $p_i x_i - w l - \sum_j p_j y_j$, where $x_i$ is its output.

Source: introduced here, for the firms of D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi,
"Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1) (2017),
54–108, Section I, which maximize profits taking prices and the wage as given. -/
noncomputable def profit (ε p : ι → ℝ) (w : ℝ) (i : ι) (l : ℝ) (y : ι → ℝ) : ℝ :=
  p i * E.output ε i l y - w * l - ∑ j, p j * y j

/-- **Profit maximization.** Sector $i$'s plan of labor $l \ge 0$ and input quantities
$y_j \ge 0$ maximizes its profit at prices $p$ and wage $w$ over all plans $l' \ge 0$,
$y_j' \ge 0$.

Source: introduced here, for the firms of D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi,
"Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1) (2017),
54–108, Section I. -/
def IsProfitMaximizing (ε p : ι → ℝ) (w : ℝ) (i : ι) (l : ℝ) (y : ι → ℝ) : Prop :=
  0 ≤ l ∧ (∀ j, 0 ≤ y j) ∧ ∀ l' (y' : ι → ℝ), 0 ≤ l' → (∀ j, 0 ≤ y' j) →
    E.profit ε p w i l' y' ≤ E.profit ε p w i l y

/-- **Utility of the household.** The Cobb–Douglas function $\prod_i c_i^{\beta_i}$ (real
powers), which orders consumption bundles as the source's utility $\sum_i \beta_i \log c_i$
does and is $0$ when some $c_i = 0$, where $\sum_i \beta_i \log c_i = -\infty$.

Source: introduced here, for the logarithmic preferences of D. Acemoglu, A. Ozdaglar and
A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review*
107(1) (2017), 54–108, Section I. -/
noncomputable def utility (c : ι → ℝ) : ℝ :=
  MathlibExt.Economics.Producer.cobbDouglas 1 E.β c

/-- **Competitive equilibrium of the multisector economy.** At the log shocks $\epsilon_i$, a
*competitive equilibrium* consists of prices $p_i$, a wage $w$, consumption $c_i$ and quantities
$l_i, x_i, x_{ij}$ such that:
- the household maximizes utility: $c_i \ge 0$, $\sum_i p_i c_i \le w + \sum_i \pi_i$, and
  $\prod_i c_i'^{\beta_i} \le \prod_i c_i^{\beta_i}$ for every $c' \ge 0$ with
  $\sum_i p_i c_i' \le w + \sum_i \pi_i$, where $\pi_i = p_i x_i - w l_i - \sum_j p_j x_{ij}$ is
  the profit of sector $i$, so that the household's income is its wage for its unit of labor and
  the sectors' profits; the product $\prod_i c_i^{\beta_i}$ orders bundles as the utility
  $\sum_i \beta_i \log c_i$ does;
- each sector maximizes profit taking the prices and the wage as given:
  $x_i = \Xi_i \zeta_i l_i^{1-\mu} \bigl(\prod_j x_{ij}^{a_{ij}}\bigr)^{\mu}$ with
  $\Xi_i = e^{\epsilon_i}$ and $\zeta_i$ the normalization constant, and $l_i \ge 0$ and
  $x_{ij} \ge 0$ maximize
  $p_i \Xi_i \zeta_i l^{1-\mu} \bigl(\prod_j y_j^{a_{ij}}\bigr)^{\mu} - w l - \sum_j p_j y_j$
  over all $l \ge 0$ and $y_j \ge 0$;
- markets clear: $c_i + \sum_j x_{ji} = x_i$ for every $i$ and $\sum_i l_i = 1$.

Source: D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic
tail risks", *American Economic Review* 107(1) (2017), 54–108, Section I, where the equilibrium
is "defined in the usual way" by these three conditions. -/
def IsCompetitiveEquilibrium (ε p : ι → ℝ) (w : ℝ) (c l x : ι → ℝ) (X : Matrix ι ι ℝ) : Prop :=
  Economics.Consumer.IsMarshallianDemand E.utility {c' | ∀ i, 0 ≤ c' i} p
      (w + ∑ i, E.profit ε p w i (l i) (X i)) c ∧
    (∀ i, E.IsProfitMaximizing ε p w i (l i) (X i) ∧ x i = E.output ε i (l i) (X i)) ∧
    (∀ i, c i + ∑ j, X j i = x i) ∧ ∑ i, l i = 1

/-- **Value added.** At prices $p_i$, gross outputs $x_i$ and intermediate input quantities
$x_{ij}$, value added is $\sum_i \bigl(p_i x_i - \sum_j p_j x_{ij}\bigr)$, the value of the
sectors' outputs net of the value of the goods they use as inputs.

Source: introduced here, for the value added of D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi,
"Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1) (2017),
54–108, Section I. -/
noncomputable def valueAdded (p x : ι → ℝ) (X : Matrix ι ι ℝ) : ℝ :=
  ∑ i, (p i * x i - ∑ j, p j * X i j)

/-- **Aggregate output.** A function $y$ of the log shocks is *aggregate output*,
$y = \log(\mathrm{GDP})$, if for every vector $\epsilon$ of log shocks there is a competitive
equilibrium with prices normalized by $\prod_i p_i^{\beta_i} = 1$ whose value added
$\mathrm{GDP}$ satisfies $y(\epsilon) = \log(\mathrm{GDP})$.

Source: D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic
tail risks", *American Economic Review* 107(1) (2017), 54–108, Section I ("we refer to the
logarithm of value added in the economy as aggregate output") and Appendix A, proof of
Proposition 1, which normalizes the price index $\prod_i p_i^{\beta_i}$ to $1$. -/
def IsAggregateOutput (y : (ι → ℝ) → ℝ) : Prop :=
  ∀ ε, ∃ (p : ι → ℝ) (w : ℝ) (c l x : ι → ℝ) (X : Matrix ι ι ℝ),
    E.IsCompetitiveEquilibrium ε p w c l x X ∧ ∏ i, p i ^ E.β i = 1 ∧
      y ε = Real.log (valueAdded p x X)

end Economy

/-- **Tail ratio of aggregate output.** For a random variable $y$ on a probability space with
standard deviation $\sigma = \operatorname{stdev}(y)$ and $\tau > 0$,
$$R(\tau) = \frac{\log \Pr(y < -\tau \sigma)}{\log \Phi(-\tau)},$$
where $\Phi$ is the standard normal CDF; $R(\tau) = +\infty$ when $\Pr(y < -\tau\sigma) = 0$.

Source: D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic
tail risks", *American Economic Review* 107(1) (2017), 54–108, Section II.A, equation (4), for
aggregate output $y$; the value at a zero probability is set here. -/
noncomputable def outputTailRatio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (y : Ω → ℝ) (τ : ℝ) : EReal :=
  let q := P {ω | y ω < -(τ * Real.sqrt (variance y P))}
  if q = 0 then ⊤ else
    ((Real.log q.toReal / Real.log (cdf (gaussianReal 0 1) (-τ)) : ℝ) : EReal)

namespace Economy

variable {ι : Type*} [Fintype ι] (E : Economy ι)

/-- **Macroeconomic tail risks of an economy.** The economy *exhibits macroeconomic tail risks*
if the tail ratio $R(\tau) = \log \Pr(y < -\tau\sigma) / \log \Phi(-\tau)$ of its aggregate output
$y = \log(\mathrm{GDP})$, with $\sigma = \operatorname{stdev}(y)$, tends to $0$ as
$\tau \to \infty$. Here $y$ is any aggregate output of the economy, a function of the log shocks
under their joint law.

Source: D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic
tail risks", *American Economic Review* 107(1) (2017), 54–108, Section II.A, equation (4) and
Definition 2. -/
def ExhibitsTailRisks : Prop :=
  ∀ y : (ι → ℝ) → ℝ, E.IsAggregateOutput y →
    Tendsto (fun τ => outputTailRatio E.shockLaw y τ) atTop (𝓝 0)

end Economy

/-- **Macroeconomic tail risks of a sequence of economies.** A sequence of economies $E_n$, the
$n$-th with $n + 1$ sectors, *exhibits macroeconomic tail risks* if for every $c > 0$ the tail
ratios $R_n(\tau) = \log \Pr(y_n < -\tau\sigma_n) / \log \Phi(-\tau)$ of their aggregate outputs
$y_n$, with $\sigma_n = \operatorname{stdev}(y_n)$, satisfy $R_n(c\sqrt{n + 1}) \to 0$ as
$n \to \infty$: the deviations are $c$ times the square root of the number of sectors. Here
$y_n$ is any aggregate output of $E_n$.

Source: D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic
tail risks", *American Economic Review* 107(1) (2017), 54–108, Section II.B, the tail ratios
$R_n(\tau_n)$ and Definition 3, for economies indexed by their number of sectors. -/
def SequenceExhibitsTailRisks (E : (n : ℕ) → Economy (Fin (n + 1))) : Prop :=
  ∀ y : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ, (∀ n, (E n).IsAggregateOutput (y n)) →
    ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ => outputTailRatio (E n).shockLaw (y n) (c * Real.sqrt (n + 1)))
        atTop (𝓝 0)

end Domains.Economics.InputOutput.MacroeconomicTailRisk
