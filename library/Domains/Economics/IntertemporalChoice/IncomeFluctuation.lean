/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# The income fluctuation problem with capital income risk

An agent with discount factor $\beta \in (0, 1)$ and utility $u(c) = c^{1-\gamma}/(1-\gamma)$,
$\gamma > 1$, chooses consumption $c_t$ to maximize $\mathbb{E}\sum_{t \ge 0} \beta^t u(c_t)$
subject to $a_{t+1} = R_{t+1}(a_t - c_t) + y_{t+1}$ and $0 \le c_t \le a_t$, with initial wealth
$a_0$ given. Gross returns $R_t$ and earnings $y_t$ are independent of each other and independent
and identically distributed over time; earnings have a density on $[\underline y, \bar y]$ with
$\underline y > 0$, and returns a density on $[\underline R, \infty)$ with $\underline R > 0$.
This module defines the primitives, the standing assumptions (A1)–(A4), consumption plans and
their wealth, feasibility, expected discounted utility and optimal plans, the problem without
earnings, and the wealth accumulation equation under a consumption function.

## Conventions

- A shock is a pair $(R, y)$ of a gross return and earnings, an element of `ℝ × ℝ` with the
  return first. A shock path is `ω : ℕ → ℝ × ℝ`, where `ω t` is the shock
  $(R_{t+1}, y_{t+1})$ realized between dates $t$ and $t + 1$. Its law is the infinite product
  `Measure.infinitePi fun _ => ν` of a per-period law `ν`, so shocks are independent and
  identically distributed over time; the per-period law `shockLaw P` is the product of the laws of
  $R$ and $y$, which makes them independent of each other.
- A consumption plan gives $c_t$ as a measurable function of the first $t$ shocks
  `fun i : Fin t => ω i`, the information available at date $t$.
- A law has a density on an interval when it is a probability measure, absolutely continuous
  with respect to Lebesgue measure, that gives the complement of the interval measure zero. The
  upper end $\bar y$ of the interval carrying earnings is the upper end of their support.
- Expectations of nonnegative quantities are lower Lebesgue integrals with values in
  $[0, \infty]$ (`ℝ≥0∞`), so an infinite expectation stays infinite. Expected discounted utility
  is $-\mathbb{E}\sum_t \beta^t c_t^{1-\gamma}/(\gamma - 1)$ in `EReal`, with
  $0^{1-\gamma} = \infty$, so that $u(0) = -\infty$; a negative consumption, which no feasible
  plan has, counts as zero.
- The constraints $0 \le c_t \le a_t$ hold almost surely.

## References

* [J. Benhabib, A. Bisin and S. Zhu, *The wealth distribution in Bewley economies with capital
  income risk*][benhabib2015wealth] (not read; unverified).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Domains.Economics.IntertemporalChoice.IncomeFluctuation

/-- **Primitives of the income fluctuation problem.** The primitives are a discount factor
$\beta$ with $0 < \beta < 1$, a coefficient $\gamma > 1$ of the utility
$u(c) = c^{1-\gamma}/(1-\gamma)$, the law of a gross return $R$, which has a density on
$[\underline R, \infty)$ for some $\underline R > 0$, and the law of earnings $y$, which has a
density on $[\underline y, \bar y]$ for some $\underline y > 0$, where $\bar y$ is the upper end of
the support of $y$: every interval $(\bar y - \varepsilon, \infty)$ with $\varepsilon > 0$ has
positive probability. A law on the real line has a density on an interval when it is a probability
measure, absolutely continuous with respect to Lebesgue measure, that gives the complement of the
interval measure zero.

Source: as defined on the repository page
[Income fluctuation problem with capital income risk](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution/fat-tails-in-bewley-models-with-investment-risk/income-fluctuation-problem-with-capital-income-risk.md),
which credits [J. Benhabib, A. Bisin and S. Zhu, *The wealth distribution in Bewley economies with
capital income risk* (Section 2, the income fluctuation problem and Assumption 1 i)–v),
p. 492)][benhabib2015wealth] (not read; unverified). -/
structure Primitives where
  /-- The discount factor $\beta$. -/
  β : ℝ
  /-- The coefficient $\gamma$ of the utility. -/
  γ : ℝ
  /-- The law of a gross return $R$. -/
  returnLaw : Measure ℝ
  /-- The law of earnings $y$. -/
  earningsLaw : Measure ℝ
  /-- The lower end $\underline R$ of the interval carrying the law of returns. -/
  returnMin : ℝ
  /-- The lower end $\underline y$ of the interval carrying the law of earnings. -/
  earningsMin : ℝ
  /-- The upper end $\bar y$ of the support of the law of earnings. -/
  earningsMax : ℝ
  /-- The discount factor is positive. -/
  β_pos : 0 < β
  /-- The discount factor is below one. -/
  β_lt_one : β < 1
  /-- The coefficient of the utility exceeds one. -/
  one_lt_γ : 1 < γ
  /-- The law of returns is a probability measure. -/
  isProbabilityMeasure_returnLaw : IsProbabilityMeasure returnLaw
  /-- The law of returns is absolutely continuous with respect to Lebesgue measure. -/
  returnLaw_ac : returnLaw ≪ volume
  /-- Returns lie in $[\underline R, \infty)$ almost surely. -/
  returnLaw_compl_Ici : returnLaw (Ici returnMin)ᶜ = 0
  /-- The lower end of the interval carrying returns is positive. -/
  returnMin_pos : 0 < returnMin
  /-- The law of earnings is a probability measure. -/
  isProbabilityMeasure_earningsLaw : IsProbabilityMeasure earningsLaw
  /-- The law of earnings is absolutely continuous with respect to Lebesgue measure. -/
  earningsLaw_ac : earningsLaw ≪ volume
  /-- Earnings lie in $[\underline y, \bar y]$ almost surely. -/
  earningsLaw_compl_Icc : earningsLaw (Icc earningsMin earningsMax)ᶜ = 0
  /-- The lower end of the interval carrying earnings is positive. -/
  earningsMin_pos : 0 < earningsMin
  /-- Earnings exceed $\bar y - \varepsilon$ with positive probability for every
  $\varepsilon > 0$. -/
  earningsLaw_Ioi_pos : ∀ ε > 0, 0 < earningsLaw (Ioi (earningsMax - ε))

namespace Primitives

instance instIsProbabilityMeasureReturnLaw (P : Primitives) : IsProbabilityMeasure P.returnLaw :=
  P.isProbabilityMeasure_returnLaw

instance instIsProbabilityMeasureEarningsLaw (P : Primitives) :
    IsProbabilityMeasure P.earningsLaw :=
  P.isProbabilityMeasure_earningsLaw

end Primitives

/-- **Standing assumptions of the income fluctuation problem.** Let the primitives have discount
factor $\beta$, utility coefficient $\gamma$, gross return $R$, earnings $y$ independent of $R$,
and upper end $\bar y$ of the support of earnings. Expectations of nonnegative random
variables take values in $[0, \infty]$. The standing assumptions are (A1)
$\beta\,\mathbb{E} R^{1-\gamma} < 1$; (A2) $\mu\,\mathbb{E} R < 1$, where
$\mu = (\beta\,\mathbb{E} R^{1-\gamma})^{1/\gamma}$; (A3) $\mathbb{P}(\beta R > 1) > 0$, and every
moment $\mathbb{E} R^k$, $k \in \mathbb{N}$, is finite; and (A4)
$\bar y^{-\gamma} < \beta\,\mathbb{E}[R\,y^{-\gamma}]$.

Source: as defined on the repository page
[Income fluctuation problem with capital income risk](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution/fat-tails-in-bewley-models-with-investment-risk/income-fluctuation-problem-with-capital-income-risk.md),
which credits [J. Benhabib, A. Bisin and S. Zhu, *The wealth distribution in Bewley economies with
capital income risk* (Section 2, the income fluctuation problem and Assumption 1 i)–v),
p. 492)][benhabib2015wealth] (not read; unverified). -/
structure StandingAssumptions (P : Primitives) : Prop where
  /-- (A1): $\beta\,\mathbb{E} R^{1-\gamma} < 1$. -/
  discountedMoment_lt_one :
    ENNReal.ofReal P.β * ∫⁻ r, ENNReal.ofReal (r ^ (1 - P.γ)) ∂P.returnLaw < 1
  /-- (A2): $\mu\,\mathbb{E} R < 1$ with $\mu = (\beta\,\mathbb{E} R^{1-\gamma})^{1/\gamma}$. -/
  growthFactor_mul_mean_lt_one :
    (ENNReal.ofReal P.β * ∫⁻ r, ENNReal.ofReal (r ^ (1 - P.γ)) ∂P.returnLaw) ^ (1 / P.γ) *
      ∫⁻ r, ENNReal.ofReal r ∂P.returnLaw < 1
  /-- (A3), first part: $\mathbb{P}(\beta R > 1) > 0$. -/
  returnLaw_discounted_gt_one_pos : 0 < P.returnLaw {r | 1 < P.β * r}
  /-- (A3), second part: every moment $\mathbb{E} R^k$, $k \in \mathbb{N}$, is finite. -/
  moment_lt_top : ∀ k : ℕ, ∫⁻ r, ENNReal.ofReal (r ^ k) ∂P.returnLaw < ∞
  /-- (A4): $\bar y^{-\gamma} < \beta\,\mathbb{E}[R\,y^{-\gamma}]$. -/
  earningsMax_rpow_lt :
    ENNReal.ofReal (P.earningsMax ^ (-P.γ)) <
      ENNReal.ofReal P.β *
        ∫⁻ z, ENNReal.ofReal (z.1 * z.2 ^ (-P.γ)) ∂P.returnLaw.prod P.earningsLaw

/-- **Law of a shock.** For primitives with a gross return $R$ and earnings $y$, the law of the
pair $(R, y)$ when $R$ and $y$ are independent: the product of their laws.

Source: as defined on the repository page
[Income fluctuation problem with capital income risk](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution/fat-tails-in-bewley-models-with-investment-risk/income-fluctuation-problem-with-capital-income-risk.md),
which credits [J. Benhabib, A. Bisin and S. Zhu, *The wealth distribution in Bewley economies with
capital income risk* (Section 2, the income fluctuation problem and Assumption 1 i)–v),
p. 492)][benhabib2015wealth] (not read; unverified). -/
noncomputable def shockLaw (P : Primitives) : Measure (ℝ × ℝ) :=
  P.returnLaw.prod P.earningsLaw

/-- **Law of a shock without earnings.** For primitives with a gross return $R$, the law of the
pair $(R, 0)$: the product of the law of $R$ and the unit mass at $0$. It replaces the law of a
shock in the problem without earnings, the same problem with $y_t = 0$.

Source: as defined on the repository page
[Income fluctuation problem with capital income risk](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution/fat-tails-in-bewley-models-with-investment-risk/income-fluctuation-problem-with-capital-income-risk.md),
which credits [J. Benhabib, A. Bisin and S. Zhu, *The wealth distribution in Bewley economies with
capital income risk* (Section 3.1, the problem with no earnings, p. 494)][benhabib2015wealth]
(not read; unverified). -/
noncomputable def shockLawWithoutEarnings (P : Primitives) : Measure (ℝ × ℝ) :=
  P.returnLaw.prod (Measure.dirac 0)

instance instIsProbabilityMeasureShockLaw (P : Primitives) : IsProbabilityMeasure (shockLaw P) := by
  unfold shockLaw
  infer_instance

instance instIsProbabilityMeasureShockLawWithoutEarnings (P : Primitives) :
    IsProbabilityMeasure (shockLawWithoutEarnings P) := by
  unfold shockLawWithoutEarnings
  infer_instance

/-- **Consumption plan.** A consumption plan assigns to each date $t \in \mathbb{N}$ a
consumption $c_t$ that is a measurable function of the shocks
$(R_1, y_1), \dots, (R_t, y_t)$ realized up to date $t$, where $(R_s, y_s)$ is the pair of the
gross return and earnings of date $s$; consumption $c_0$ is a constant.

The encoding of the agent's choice of consumption as such a plan is introduced here.

Source: as defined on the repository page
[Income fluctuation problem with capital income risk](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution/fat-tails-in-bewley-models-with-investment-risk/income-fluctuation-problem-with-capital-income-risk.md),
which credits [J. Benhabib, A. Bisin and S. Zhu, *The wealth distribution in Bewley economies with
capital income risk* (Section 2, the income fluctuation problem and Assumption 1 i)–v),
p. 492)][benhabib2015wealth] (not read; unverified). -/
structure ConsumptionPlan where
  /-- Consumption at date $t$ as a function of the first $t$ shocks. -/
  consumption : (t : ℕ) → (Fin t → ℝ × ℝ) → ℝ
  /-- Consumption at each date is a measurable function of the first shocks. -/
  measurable_consumption : ∀ t, Measurable (consumption t)

/-- **Wealth under a consumption plan.** For a consumption plan $c$, an initial wealth $a_0$ and a
sequence of shocks $(R_{t+1}, y_{t+1})$, $t \in \mathbb{N}$, of gross returns and earnings,
wealth starts at $a_0$ and satisfies $a_{t+1} = R_{t+1}(a_t - c_t) + y_{t+1}$, where $c_t$ is the
consumption the plan assigns to the shocks up to date $t$.

Source: as defined on the repository page
[Income fluctuation problem with capital income risk](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution/fat-tails-in-bewley-models-with-investment-risk/income-fluctuation-problem-with-capital-income-risk.md),
which credits [J. Benhabib, A. Bisin and S. Zhu, *The wealth distribution in Bewley economies with
capital income risk* (Section 2, the income fluctuation problem and Assumption 1 i)–v),
p. 492)][benhabib2015wealth] (not read; unverified). -/
noncomputable def ConsumptionPlan.wealth (c : ConsumptionPlan) (a₀ : ℝ) (ω : ℕ → ℝ × ℝ) :
    ℕ → ℝ
  | 0 => a₀
  | t + 1 => (ω t).1 * (c.wealth a₀ ω t - c.consumption t fun i : Fin t => ω i) + (ω t).2

/-- **Feasible consumption plan.** Let $\nu$ be a law of a pair $(R, y)$ of a gross return and
earnings, and let the shocks $(R_{t+1}, y_{t+1})$, $t \in \mathbb{N}$, be independent with law
$\nu$. A consumption plan $c$ is feasible from an initial wealth $a_0$ if almost surely
$0 \le c_t \le a_t$ for every date $t$, where $c_t$ is its consumption and $a_t$ its wealth.

The almost sure reading of the constraints is introduced here.

Source: as defined on the repository page
[Income fluctuation problem with capital income risk](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution/fat-tails-in-bewley-models-with-investment-risk/income-fluctuation-problem-with-capital-income-risk.md),
which credits [J. Benhabib, A. Bisin and S. Zhu, *The wealth distribution in Bewley economies with
capital income risk* (Section 2, the income fluctuation problem and Assumption 1 i)–v),
p. 492)][benhabib2015wealth] (not read; unverified). -/
def ConsumptionPlan.IsFeasible (ν : Measure (ℝ × ℝ)) (a₀ : ℝ) (c : ConsumptionPlan) : Prop :=
  ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => ν, ∀ t,
    0 ≤ c.consumption t (fun i : Fin t => ω i) ∧
      c.consumption t (fun i : Fin t => ω i) ≤ c.wealth a₀ ω t

/-- **Expected discounted utility.** Let the primitives have discount factor $\beta$ and utility
coefficient $\gamma$, so that $u(c) = c^{1-\gamma}/(1-\gamma)$ for $c > 0$, extended by
$u(c) = -\infty$ for $c \le 0$. For a law $\nu$ of a pair of a gross return and earnings and a
consumption plan $c$, the expected discounted utility of $c$ is the extended real number
$\mathbb{E}\sum_{t \ge 0} \beta^t u(c_t) = -\mathbb{E}\sum_{t \ge 0}
\beta^t c_t^{1-\gamma}/(\gamma - 1)$, where the last expectation, of a nonnegative random
variable, lies in $[0, \infty]$ and the shocks $(R_{t+1}, y_{t+1})$, $t \in \mathbb{N}$, are
independent with law $\nu$.

The extended real encoding, with $u(c) = -\infty$ for $c \le 0$, is introduced here.

Source: as defined on the repository page
[Income fluctuation problem with capital income risk](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution/fat-tails-in-bewley-models-with-investment-risk/income-fluctuation-problem-with-capital-income-risk.md),
which credits [J. Benhabib, A. Bisin and S. Zhu, *The wealth distribution in Bewley economies with
capital income risk* (Section 2, the income fluctuation problem and Assumption 1 i)–v),
p. 492)][benhabib2015wealth] (not read; unverified). -/
noncomputable def expectedUtility (P : Primitives) (ν : Measure (ℝ × ℝ)) (c : ConsumptionPlan) :
    EReal :=
  -((∫⁻ ω, ∑' t, ENNReal.ofReal (P.β ^ t / (P.γ - 1)) *
      ENNReal.ofReal (c.consumption t fun i : Fin t => ω i) ^ (1 - P.γ)
      ∂Measure.infinitePi fun _ : ℕ => ν : ℝ≥0∞) : EReal)

/-- **Optimal consumption plan.** Let the primitives have discount factor $\beta$ and utility
$u$, and let $\nu$ be a law of a pair $(R, y)$ of a gross return and earnings. A consumption plan
$c$ is optimal from an initial wealth $a_0$ if it is feasible from $a_0$ and its expected
discounted utility $\mathbb{E}\sum_{t \ge 0} \beta^t u(c_t)$ is at least that of every consumption
plan feasible from $a_0$: it maximizes expected discounted utility subject to
$a_{t+1} = R_{t+1}(a_t - c_t) + y_{t+1}$ and $0 \le c_t \le a_t$, with the shocks
$(R_{t+1}, y_{t+1})$ independent with law $\nu$. With the law of a shock of the primitives this is
the income fluctuation problem, and with the law of a shock without earnings it is the problem
without earnings.

Source: as defined on the repository page
[Income fluctuation problem with capital income risk](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution/fat-tails-in-bewley-models-with-investment-risk/income-fluctuation-problem-with-capital-income-risk.md),
which credits [J. Benhabib, A. Bisin and S. Zhu, *The wealth distribution in Bewley economies with
capital income risk* (Section 2, the income fluctuation problem and Assumption 1 i)–v), p. 492;
Section 3.1, the problem with no earnings, p. 494)][benhabib2015wealth] (not read; unverified). -/
def IsOptimal (P : Primitives) (ν : Measure (ℝ × ℝ)) (a₀ : ℝ) (c : ConsumptionPlan) : Prop :=
  c.IsFeasible ν a₀ ∧
    ∀ c' : ConsumptionPlan, c'.IsFeasible ν a₀ → expectedUtility P ν c' ≤ expectedUtility P ν c

/-- **Wealth accumulation under a consumption function.** For a consumption function $c$ of
current wealth, an initial wealth $a_0$ and a sequence of shocks $(R_{t+1}, y_{t+1})$,
$t \in \mathbb{N}$, of gross returns and earnings, wealth starts at $a_0$ and follows the wealth
accumulation equation $a_{t+1} = R_{t+1}(a_t - c(a_t)) + y_{t+1}$.

Source: as defined on the repository page
[Income fluctuation problem with capital income risk](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution/fat-tails-in-bewley-models-with-investment-risk/income-fluctuation-problem-with-capital-income-risk.md),
which credits [J. Benhabib, A. Bisin and S. Zhu, *The wealth distribution in Bewley economies with
capital income risk* (Section 4, (4), p. 496)][benhabib2015wealth] (not read; unverified). -/
noncomputable def wealthUnder (c : ℝ → ℝ) (a₀ : ℝ) (ω : ℕ → ℝ × ℝ) : ℕ → ℝ
  | 0 => a₀
  | t + 1 => (ω t).1 * (wealthUnder c a₀ ω t - c (wealthUnder c a₀ ω t)) + (ω t).2

-- Expected discounted utility as the negative of an expectation in `[0, ∞]`. The definition is
-- not exposed, so other modules and the tests go through this equation.
theorem expectedUtility_eq (P : Primitives) (ν : Measure (ℝ × ℝ)) (c : ConsumptionPlan) :
    expectedUtility P ν c =
      -((∫⁻ ω, ∑' t, ENNReal.ofReal (P.β ^ t / (P.γ - 1)) *
        ENNReal.ofReal (c.consumption t fun i : Fin t => ω i) ^ (1 - P.γ)
        ∂Measure.infinitePi fun _ : ℕ => ν : ℝ≥0∞) : EReal) := by
  rw [expectedUtility]

-- Wealth under a consumption function starts at the initial wealth.
theorem wealthUnder_zero (c : ℝ → ℝ) (a₀ : ℝ) (ω : ℕ → ℝ × ℝ) : wealthUnder c a₀ ω 0 = a₀ := by
  rw [wealthUnder]

-- The wealth accumulation equation under a consumption function.
theorem wealthUnder_succ (c : ℝ → ℝ) (a₀ : ℝ) (ω : ℕ → ℝ × ℝ) (t : ℕ) :
    wealthUnder c a₀ ω (t + 1) =
      (ω t).1 * (wealthUnder c a₀ ω t - c (wealthUnder c a₀ ω t)) + (ω t).2 := by
  rw [wealthUnder]

end Domains.Economics.IntertemporalChoice.IncomeFluctuation
