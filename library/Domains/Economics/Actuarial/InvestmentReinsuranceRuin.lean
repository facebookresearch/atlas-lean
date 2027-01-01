/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Actuarial.LundbergStockInvestment
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Ruin with investment and proportional reinsurance: the model

An insurer with a classical compound-Poisson risk process invests the amount `A t` in a stock
whose price is a geometric Brownian motion and retains the proportion `b t` of each claim,
paying the reinsurance premium rate `c(b t)`. This file sets up the parameters, the strategies,
the controlled surplus (built on `Actuarial.LundbergStockInvestment.localBrownianIntegral`), the
survival probability under a strategy and its supremum over all strategies, and the
Hamilton–Jacobi–Bellman equation of the problem with its feedback investment
`A*(x) = -μ f'(x) / (σ² f''(x))`. It shows that for a solution `f` of the equation the feedback
investment is nonnegative and maximizes the bracket of the equation over all investments.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Actuarial.InvestmentReinsuranceRuin

open Actuarial.LundbergStockInvestment (localBrownianIntegral)
open ProbabilityTheory.PoissonProcess (hittingTime)

/-- **Parameters of the risk model with investment and proportional reinsurance.** The premium
rate is $c > 0$, claims arrive at rate $\lambda > 0$, and the stock price
$Z_t = \exp\bigl(\sigma W_t + (\mu - \tfrac12 \sigma^2) t\bigr)$ has $\sigma, \mu > 0$. The
reinsurance premium rate $c : [0, 1] \to [0, \infty]$ for the retained proportion $b$ is
decreasing and continuous with $c(1) = 0$ and $\lim_{b \uparrow 1} c(b)/(1 - b) > 0$, and for
some $\underline b > 0$, $c(b) > c$ for $b < \underline b$ and $c(b) \le c$ for
$b \ge \underline b$.

Taking the reinsurance premium rate as a function on the real numbers with values in
$[0, \infty]$ and the conditions on $[0, 1]$, and reading the limit condition as the existence
of the limit in $(0, \infty]$, are introduced here.

Source: as defined on the repository page
[Minimizing the ruin probability by investment and proportional reinsurance](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/optimal-reinsurance/minimizing-ruin-by-investment-and-proportional-reinsurance.md),
which credits [H. Schmidli, *On minimizing the ruin probability by investment and reinsurance*
(Section 1 (the model and the assumptions on $c(b)$), Section 2, equations (1) and (2), and
Theorem 1)][schmidli2002minimizing] (not read; unverified). -/
structure Params where
  /-- The premium rate $c$. -/
  c : ℝ
  /-- The claim arrival rate $\lambda$. -/
  rate : ℝ≥0
  /-- The drift $\mu$ of the stock. -/
  μ : ℝ
  /-- The volatility $\sigma$ of the stock. -/
  σ : ℝ
  /-- The reinsurance premium rate $c(b)$ for the retained proportion $b$. -/
  cost : ℝ → ℝ≥0∞
  /-- The premium rate is positive. -/
  c_pos : 0 < c
  /-- The claim arrival rate is positive. -/
  rate_pos : 0 < rate
  /-- The drift of the stock is positive. -/
  μ_pos : 0 < μ
  /-- The volatility of the stock is positive. -/
  σ_pos : 0 < σ
  /-- The reinsurance premium rate is decreasing on $[0, 1]$. -/
  antitoneOn_cost : AntitoneOn cost (Icc 0 1)
  /-- The reinsurance premium rate is continuous on $[0, 1]$. -/
  continuousOn_cost : ContinuousOn cost (Icc 0 1)
  /-- Retaining every claim costs nothing: $c(1) = 0$. -/
  cost_one : cost 1 = 0
  /-- The limit $\lim_{b \uparrow 1} c(b)/(1 - b)$ exists in $(0, \infty]$. -/
  tendsto_cost_div : ∃ L : ℝ≥0∞, 0 < L ∧
    Tendsto (fun b ↦ cost b / ENNReal.ofReal (1 - b)) (𝓝[<] 1) (𝓝 L)
  /-- For some $\underline b > 0$, $c(b) > c$ for $b < \underline b$ and $c(b) \le c$ for
  $b \ge \underline b$. -/
  exists_threshold : ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Icc (0 : ℝ) 1,
    (b < b₀ → ENNReal.ofReal c < cost b) ∧ (b₀ ≤ b → cost b ≤ ENNReal.ofReal c)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

-- The retention levels `b ∈ [0, 1]` with a finite reinsurance premium rate `c(b) < ∞`.
@[nolint docBlame]
abbrev FiniteRetention (p : Params) : Type := {b : ℝ // b ∈ Icc (0 : ℝ) 1 ∧ p.cost b < ∞}

/-- **Investment and reinsurance strategies.** A strategy is a pair $(A, b)$ of processes that
are predictable with respect to the filtration $\mathcal F$, with $A$ locally bounded and
$b_t \in [0, 1]$: the insurer holds the amount $A_t$ in the stock and retains the proportion
$b_t$ of each claim.

Reading local boundedness as the boundedness of every path on every bounded time interval, and
taking $b$ with values in the retention levels with a finite premium rate, with premium paths
integrable over bounded time intervals, are introduced here.

Source: as defined on the repository page
[Minimizing the ruin probability by investment and proportional reinsurance](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/optimal-reinsurance/minimizing-ruin-by-investment-and-proportional-reinsurance.md),
which credits [H. Schmidli, *On minimizing the ruin probability by investment and reinsurance*
(Section 1 (the model and the assumptions on $c(b)$), Section 2, equations (1) and (2), and
Theorem 1)][schmidli2002minimizing] (not read; unverified). -/
def IsStrategy (p : Params) (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ)
    (b : ℝ≥0 → Ω → FiniteRetention p) : Prop :=
  -- An infinite or non-integrable premium leads to ruin, so admitting only finite premium rates
  -- integrable over bounded time intervals leaves the supremum of the survival probabilities
  -- unchanged.
  IsStronglyPredictable F A ∧ IsStronglyPredictable F (fun t ω ↦ (b t ω).1) ∧
    (∀ ω (t : ℝ≥0), BddAbove ((fun s ↦ |A s ω|) '' Iic t)) ∧
    ∀ ω (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ (p.cost (b s.toNNReal ω).1).toReal) volume 0 t

/-- **Controlled surplus.** Let the claims arrive at the jump times $T_1 \le T_2 \le \dots$ of
the counting process $N$, with sizes $Y_1, Y_2, \dots$, so that the aggregate claims are
$S_t = \sum_{k=1}^{N_t} Y_k$, and let $W$ be a Brownian motion. Under a strategy $(A, b)$, the
surplus with initial capital $u$ solves

$$dX_t = \bigl(c - c(b_t) + \mu A_t\bigr)\, dt + \sigma A_t\, dW_t - b_t\, dS_t, \qquad X_0 = u,$$

that is,

$$X_t = u + \int_0^t \bigl(c - c(b_s) + \mu A_s\bigr)\, ds + \sigma \int_0^t A_s\, dW_s -
  \sum_{k=1}^{N_t} b_{T_k} Y_k.$$

Reading the integral against $S$ as the sum over the claims up to time $t$, the claim time $T_k$
as the first time at which $N$ reaches $k$, the claim sizes as indexed from $0$ (the first claim
has index $0$), and the integral against $W$ as the local Itô integral of the repository's model
of ruin with investment in a stock (a process with continuous paths that is, at each time, the
limit in probability of the Itô integrals of the truncations $\max(-n, \min(A, n))$, and $0$ when
no such process exists), are introduced here.

Source: as defined on the repository page
[Minimizing the ruin probability by investment and proportional reinsurance](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/optimal-reinsurance/minimizing-ruin-by-investment-and-proportional-reinsurance.md),
which credits [H. Schmidli, *On minimizing the ruin probability by investment and reinsurance*
(Section 1 (the model and the assumptions on $c(b)$), Section 2, equations (1) and (2), and
Theorem 1)][schmidli2002minimizing] (not read; unverified). -/
noncomputable def surplus (p : Params) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (W A : ℝ≥0 → Ω → ℝ) (b : ℝ≥0 → Ω → FiniteRetention p)
    (u : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  -- When `W` is a Brownian motion for `F`, the Itô integrals of the truncations of a locally
  -- bounded predictable `A` converge in probability to a process with continuous paths, so
  -- `localBrownianIntegral` is then the stochastic integral of `A` and its default value `0` is
  -- not used.
  u + (∫ s in (0 : ℝ)..t, (p.c - (p.cost (b s.toNNReal ω).1).toReal + p.μ * A s.toNNReal ω)) +
    p.σ * localBrownianIntegral P F W A t ω -
    ∑ k ∈ Finset.range (N t ω), (b (hittingTime N (k + 1) ω) ω).1 * Y k ω

/-- **Survival probability under a strategy.** With the ruin time
$\tau = \inf\{t \ge 0 : X_t < 0\}$ of the surplus $X$ under the strategy $(A, b)$ with initial
capital $u$, the survival probability is $P[\tau = \infty]$, the probability that the surplus
never becomes negative.

Source: as defined on the repository page
[Minimizing the ruin probability by investment and proportional reinsurance](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/optimal-reinsurance/minimizing-ruin-by-investment-and-proportional-reinsurance.md),
which credits [H. Schmidli, *On minimizing the ruin probability by investment and reinsurance*
(Section 1 (the model and the assumptions on $c(b)$), Section 2, equations (1) and (2), and
Theorem 1)][schmidli2002minimizing] (not read; unverified). -/
noncomputable def survivalProbability (p : Params) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (W A : ℝ≥0 → Ω → ℝ) (b : ℝ≥0 → Ω → FiniteRetention p)
    (u : ℝ) : ℝ≥0∞ :=
  P {ω | ∀ t : ℝ≥0, 0 ≤ surplus p P F N Y W A b u t ω}

/-- **Maximal survival probability.** The maximal survival probability with initial capital $u$
is $\delta(u) = \sup_{(A, b)} P[\tau = \infty]$, the supremum of the survival probabilities over
all strategies $(A, b)$.

Source: as defined on the repository page
[Minimizing the ruin probability by investment and proportional reinsurance](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/optimal-reinsurance/minimizing-ruin-by-investment-and-proportional-reinsurance.md),
which credits [H. Schmidli, *On minimizing the ruin probability by investment and reinsurance*
(Section 1 (the model and the assumptions on $c(b)$), Section 2, equations (1) and (2), and
Theorem 1)][schmidli2002minimizing] (not read; unverified). -/
noncomputable def maxSurvivalProbability (p : Params) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ⨆ (A : ℝ≥0 → Ω → ℝ) (b : ℝ≥0 → Ω → FiniteRetention p) (_ : IsStrategy p F A b),
    survivalProbability p P F N Y W A b u

/-- **Bracket of the Hamilton–Jacobi–Bellman equation.** For a function $f$ on $[0, \infty)$,
extended by $f(x) = 0$ for $x < 0$, and a claim size $Y_1$, the bracket at $u \ge 0$ for the
retention level $b \in [0, 1]$ and the investment $A$ is

$$\tfrac12 \sigma^2 A^2 f''(u) + \bigl(c - c(b) + \mu A\bigr) f'(u) +
  \lambda\bigl(E[f(u - bY_1)] - f(u)\bigr).$$

Restricting the retention levels to those with a finite reinsurance premium rate $c(b) < \infty$,
and taking $f'$ and $f''$ as derivatives within $[0, \infty)$, one-sided at $0$, are introduced
here.

Source: as defined on the repository page
[Minimizing the ruin probability by investment and proportional reinsurance](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/optimal-reinsurance/minimizing-ruin-by-investment-and-proportional-reinsurance.md),
which credits [H. Schmidli, *On minimizing the ruin probability by investment and reinsurance*
(Section 1 (the model and the assumptions on $c(b)$), Section 2, equations (1) and (2), and
Theorem 1)][schmidli2002minimizing] (not read; unverified). -/
noncomputable def hjbBracket (p : Params) (P : Measure Ω) (Y₁ : Ω → ℝ) (f : ℝ → ℝ) (u : ℝ)
    (b : FiniteRetention p) (A : ℝ) : ℝ :=
  p.σ ^ 2 / 2 * A ^ 2 * iteratedDerivWithin 2 f (Ici 0) u +
    (p.c - (p.cost b.1).toReal + p.μ * A) * derivWithin f (Ici 0) u +
    p.rate * ((∫ ω, f (u - b.1 * Y₁ ω) ∂P) - f u)

/-- **Solution of the Hamilton–Jacobi–Bellman equation.** A function
$f : [0, \infty) \to [0, \infty)$, extended by $f(x) = 0$ for $x < 0$, is a solution when it is
strictly increasing and twice continuously differentiable and

$$\sup_{b \in [0, 1]} \sup_{A \ge 0} \Bigl[\tfrac12 \sigma^2 A^2 f''(u) +
  \bigl(c - c(b) + \mu A\bigr) f'(u) + \lambda\bigl(E[f(u - bY_1)] - f(u)\bigr)\Bigr] = 0,
  \qquad u \ge 0.$$

Reading the equation as the statement that $0$ is the least upper bound of the brackets over the
retention levels $b \in [0, 1]$ with $c(b) < \infty$ and the investments $A \ge 0$, with the
derivatives taken within $[0, \infty)$, is introduced here.

Source: as defined on the repository page
[Minimizing the ruin probability by investment and proportional reinsurance](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/optimal-reinsurance/minimizing-ruin-by-investment-and-proportional-reinsurance.md),
which credits [H. Schmidli, *On minimizing the ruin probability by investment and reinsurance*
(Section 1 (the model and the assumptions on $c(b)$), Section 2, equations (1) and (2), and
Theorem 1)][schmidli2002minimizing] (not read; unverified). -/
def IsHJBSolution (p : Params) (P : Measure Ω) (Y₁ : Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x < 0, f x = 0) ∧ (∀ x ∈ Ici (0 : ℝ), 0 ≤ f x) ∧ StrictMonoOn f (Ici 0) ∧
    ContDiffOn ℝ 2 f (Ici 0) ∧
    ∀ u ∈ Ici (0 : ℝ),
      IsLUB {r | ∃ b : FiniteRetention p, ∃ A ∈ Ici (0 : ℝ), r = hjbBracket p P Y₁ f u b A} 0

/-- **Feedback investment.** For a solution $f$ of the Hamilton–Jacobi–Bellman equation, the
feedback investment at the surplus level $x$ is $A^*(x) = -\mu f'(x) / (\sigma^2 f''(x))$.

Taking $f'$ and $f''$ as derivatives within $[0, \infty)$, and reading $A^*(x)$ as $0$ where
$f''(x) = 0$ (where also $f'(x) = 0$), are introduced here.

Source: as defined on the repository page
[Minimizing the ruin probability by investment and proportional reinsurance](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Economics/actuarial-mathematics/reinsurance-and-risk-sharing/optimal-reinsurance/minimizing-ruin-by-investment-and-proportional-reinsurance.md),
which credits [H. Schmidli, *On minimizing the ruin probability by investment and reinsurance*
(Section 1 (the model and the assumptions on $c(b)$), Section 2, equations (1) and (2), and
Theorem 1)][schmidli2002minimizing] (not read; unverified). -/
noncomputable def feedbackInvestment (p : Params) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(p.μ * derivWithin f (Ici 0) x) / (p.σ ^ 2 * iteratedDerivWithin 2 f (Ici 0) x)

-- The defining formulas, for use outside this module.
theorem isStrategy_iff (p : Params) (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ)
    (b : ℝ≥0 → Ω → FiniteRetention p) :
    IsStrategy p F A b ↔ IsStronglyPredictable F A ∧
      IsStronglyPredictable F (fun t ω ↦ (b t ω).1) ∧
      (∀ ω (t : ℝ≥0), BddAbove ((fun s ↦ |A s ω|) '' Iic t)) ∧
      ∀ ω (t : ℝ≥0),
        IntervalIntegrable (fun s : ℝ ↦ (p.cost (b s.toNNReal ω).1).toReal) volume 0 t := by
  rw [IsStrategy]

theorem surplus_eq (p : Params) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (N : ℝ≥0 → Ω → ℕ)
    (Y : ℕ → Ω → ℝ) (W A : ℝ≥0 → Ω → ℝ) (b : ℝ≥0 → Ω → FiniteRetention p) (u : ℝ) (t : ℝ≥0)
    (ω : Ω) :
    surplus p P F N Y W A b u t ω =
      u + (∫ s in (0 : ℝ)..t,
          (p.c - (p.cost (b s.toNNReal ω).1).toReal + p.μ * A s.toNNReal ω)) +
        p.σ * localBrownianIntegral P F W A t ω -
        ∑ k ∈ Finset.range (N t ω), (b (hittingTime N (k + 1) ω) ω).1 * Y k ω := by
  rw [surplus]

theorem survivalProbability_eq (p : Params) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (W A : ℝ≥0 → Ω → ℝ) (b : ℝ≥0 → Ω → FiniteRetention p)
    (u : ℝ) :
    survivalProbability p P F N Y W A b u =
      P {ω | ∀ t : ℝ≥0, 0 ≤ surplus p P F N Y W A b u t ω} := by
  rw [survivalProbability]

theorem maxSurvivalProbability_eq (p : Params) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (u : ℝ) :
    maxSurvivalProbability p P F N Y W u =
      ⨆ (A : ℝ≥0 → Ω → ℝ) (b : ℝ≥0 → Ω → FiniteRetention p) (_ : IsStrategy p F A b),
        survivalProbability p P F N Y W A b u := by
  rw [maxSurvivalProbability]

theorem hjbBracket_eq (p : Params) (P : Measure Ω) (Y₁ : Ω → ℝ) (f : ℝ → ℝ) (u : ℝ)
    (b : FiniteRetention p) (A : ℝ) :
    hjbBracket p P Y₁ f u b A =
      p.σ ^ 2 / 2 * A ^ 2 * iteratedDerivWithin 2 f (Ici 0) u +
        (p.c - (p.cost b.1).toReal + p.μ * A) * derivWithin f (Ici 0) u +
        p.rate * ((∫ ω, f (u - b.1 * Y₁ ω) ∂P) - f u) := by
  rw [hjbBracket]

theorem isHJBSolution_iff (p : Params) (P : Measure Ω) (Y₁ : Ω → ℝ) (f : ℝ → ℝ) :
    IsHJBSolution p P Y₁ f ↔ (∀ x < 0, f x = 0) ∧ (∀ x ∈ Ici (0 : ℝ), 0 ≤ f x) ∧
      StrictMonoOn f (Ici 0) ∧ ContDiffOn ℝ 2 f (Ici 0) ∧
      ∀ u ∈ Ici (0 : ℝ),
        IsLUB {r | ∃ b : FiniteRetention p, ∃ A ∈ Ici (0 : ℝ), r = hjbBracket p P Y₁ f u b A}
          0 := by
  rw [IsHJBSolution]

theorem feedbackInvestment_eq (p : Params) (f : ℝ → ℝ) (x : ℝ) :
    feedbackInvestment p f x =
      -(p.μ * derivWithin f (Ici 0) x) / (p.σ ^ 2 * iteratedDerivWithin 2 f (Ici 0) x) := by
  rw [feedbackInvestment]

-- Where `f' > 0` and `f'' < 0`, the feedback investment maximizes the quadratic part of the
-- bracket: the difference is `σ² f'' (A - A*)² / 2 ≤ 0`.
private theorem hjbBracket_le_of_derivWithin_pos (p : Params) (P : Measure Ω) (Y₁ : Ω → ℝ)
    (f : ℝ → ℝ) {u : ℝ} (b : FiniteRetention p) (A : ℝ) (h1 : 0 < derivWithin f (Ici 0) u)
    (h2 : iteratedDerivWithin 2 f (Ici 0) u < 0) :
    hjbBracket p P Y₁ f u b A ≤ hjbBracket p P Y₁ f u b (feedbackInvestment p f u) := by
  have hσ : 0 < p.σ ^ 2 := pow_pos p.σ_pos 2
  have hσ0 : p.σ ≠ 0 := p.σ_pos.ne'
  have hd2 : iteratedDerivWithin 2 f (Ici 0) u ≠ 0 := h2.ne
  have key : p.σ ^ 2 * iteratedDerivWithin 2 f (Ici 0) u * feedbackInvestment p f u =
      -(p.μ * derivWithin f (Ici 0) u) := by
    rw [feedbackInvestment]
    field_simp
  have hdiff : hjbBracket p P Y₁ f u b (feedbackInvestment p f u) - hjbBracket p P Y₁ f u b A =
      -(p.σ ^ 2 / 2 * iteratedDerivWithin 2 f (Ici 0) u * (A - feedbackInvestment p f u) ^ 2) := by
    simp only [hjbBracket]
    linear_combination (feedbackInvestment p f u - A) * key
  have hq : p.σ ^ 2 / 2 * iteratedDerivWithin 2 f (Ici 0) u *
      (A - feedbackInvestment p f u) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  linarith

-- Full retention `b = 1`, whose premium rate is `c(1) = 0`.
private def oneRetention (p : Params) : FiniteRetention p :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [p.cost_one]⟩

-- The upper bound `0` of the brackets, at full retention.
private theorem hjbBracket_one_le_zero {p : Params} {P : Measure Ω} {Y₁ : Ω → ℝ} {f : ℝ → ℝ}
    (hf : IsHJBSolution p P Y₁ f) {u : ℝ} (hu : 0 ≤ u) {A : ℝ} (hA : 0 ≤ A) :
    hjbBracket p P Y₁ f u (oneRetention p) A ≤ 0 :=
  (hf.2.2.2.2 u hu).1 ⟨oneRetention p, A, hA, rfl⟩

-- Where `f' > 0`, the equation forces `f'' < 0`: otherwise the brackets at `b = 1` grow without
-- bound in `A`.
private theorem iteratedDerivWithin_neg {p : Params} {P : Measure Ω} {Y₁ : Ω → ℝ} {f : ℝ → ℝ}
    (hf : IsHJBSolution p P Y₁ f) {u : ℝ} (hu : 0 ≤ u) (h1 : 0 < derivWithin f (Ici 0) u) :
    iteratedDerivWithin 2 f (Ici 0) u < 0 := by
  by_contra h2
  replace h2 := not_lt.mp h2
  obtain ⟨R, hR⟩ : ∃ R, R = p.rate * ((∫ ω, f (u - 1 * Y₁ ω) ∂P) - f u) := ⟨_, rfl⟩
  have hμd : 0 < p.μ * derivWithin f (Ici 0) u := mul_pos p.μ_pos h1
  have hμ0 : p.μ ≠ 0 := p.μ_pos.ne'
  have hd10 : derivWithin f (Ici 0) u ≠ 0 := h1.ne'
  set A := (|p.c * derivWithin f (Ici 0) u + R| + 1) / (p.μ * derivWithin f (Ici 0) u) with hAdef
  have hA : 0 ≤ A := div_nonneg (by positivity) hμd.le
  have hAμ : p.μ * A * derivWithin f (Ici 0) u = |p.c * derivWithin f (Ici 0) u + R| + 1 := by
    rw [hAdef]
    field_simp
  have hle := hjbBracket_one_le_zero hf hu hA
  simp only [hjbBracket, oneRetention, p.cost_one, ENNReal.toReal_zero, sub_zero, ← hR] at hle
  have hq : 0 ≤ p.σ ^ 2 / 2 * A ^ 2 * iteratedDerivWithin 2 f (Ici 0) u :=
    mul_nonneg (by positivity) h2
  nlinarith [le_abs_self (p.c * derivWithin f (Ici 0) u + R),
    neg_abs_le (p.c * derivWithin f (Ici 0) u + R)]

-- Where `f' = 0`, the equation forces `f'' = 0`: `f'' > 0` makes the brackets at `b = 1`
-- unbounded, and `f'' < 0` would make `f'` negative to the right of `u`.
private theorem iteratedDerivWithin_eq_zero {p : Params} {P : Measure Ω} {Y₁ : Ω → ℝ}
    {f : ℝ → ℝ} (hf : IsHJBSolution p P Y₁ f) {u : ℝ} (hu : 0 ≤ u)
    (h1 : derivWithin f (Ici 0) u = 0) : iteratedDerivWithin 2 f (Ici 0) u = 0 := by
  apply le_antisymm
  · by_contra h2
    replace h2 := not_le.mp h2
    obtain ⟨R, hR⟩ : ∃ R, R = p.rate * ((∫ ω, f (u - 1 * Y₁ ω) ∂P) - f u) := ⟨_, rfl⟩
    have hq : 0 < p.σ ^ 2 / 2 * iteratedDerivWithin 2 f (Ici 0) u :=
      mul_pos (by have := p.σ_pos; positivity) h2
    have hσ0 : p.σ ≠ 0 := p.σ_pos.ne'
    have hd20 : iteratedDerivWithin 2 f (Ici 0) u ≠ 0 := h2.ne'
    set A := (|R| + 1) / (p.σ ^ 2 / 2 * iteratedDerivWithin 2 f (Ici 0) u) + 1 with hAdef
    have hA1 : 1 ≤ A := by
      have : 0 ≤ (|R| + 1) / (p.σ ^ 2 / 2 * iteratedDerivWithin 2 f (Ici 0) u) :=
        div_nonneg (by positivity) hq.le
      linarith
    have hqA : p.σ ^ 2 / 2 * iteratedDerivWithin 2 f (Ici 0) u * A ≥ |R| + 1 := by
      have : p.σ ^ 2 / 2 * iteratedDerivWithin 2 f (Ici 0) u *
          ((|R| + 1) / (p.σ ^ 2 / 2 * iteratedDerivWithin 2 f (Ici 0) u)) = |R| + 1 := by
        field_simp
      nlinarith
    have hle := hjbBracket_one_le_zero hf hu (by linarith : (0 : ℝ) ≤ A)
    simp only [hjbBracket, oneRetention, p.cost_one, ENNReal.toReal_zero, sub_zero, ← hR, h1,
      mul_zero, add_zero] at hle
    nlinarith [le_abs_self R, neg_abs_le R]
  · have hmono : MonotoneOn f (Ici 0) := hf.2.2.1.monotoneOn
    have hnonneg : ∀ x, 0 ≤ derivWithin f (Ici 0) x := fun x ↦ hmono.derivWithin_nonneg
    have hmin : IsLocalMinOn (derivWithin f (Ici 0)) (Ici 0) u :=
      Filter.Eventually.of_forall fun x ↦ by rw [h1]; exact hnonneg x
    have hdiff : DifferentiableWithinAt ℝ (derivWithin f (Ici 0)) (Ici 0) u :=
      ((hf.2.2.2.1.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)).differentiableOn
        one_ne_zero) u hu
    have hderiv : HasDerivWithinAt (derivWithin f (Ici 0)) (iteratedDerivWithin 2 f (Ici 0) u)
        (Ici 0) u := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact hdiff.hasDerivWithinAt
    have hcone : (1 : ℝ) ∈ posTangentConeAt (Ici 0) u :=
      mem_posTangentConeAt_of_segment_subset (by
        rw [segment_eq_Icc (by linarith)]
        exact fun x hx ↦ le_trans hu hx.1)
    simpa using hmin.hasFDerivWithinAt_nonneg hderiv.hasFDerivWithinAt hcone

-- For a solution of the equation, the feedback investment is nonnegative.
theorem feedbackInvestment_nonneg {p : Params} {P : Measure Ω} {Y₁ : Ω → ℝ} {f : ℝ → ℝ}
    (hf : IsHJBSolution p P Y₁ f) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ feedbackInvestment p f u := by
  have hmono : MonotoneOn f (Ici 0) := hf.2.2.1.monotoneOn
  rcases (hmono.derivWithin_nonneg (x := u)).lt_or_eq with h1 | h1
  · have h2 := iteratedDerivWithin_neg hf hu h1
    have hσ : 0 < p.σ ^ 2 := pow_pos p.σ_pos 2
    rw [feedbackInvestment, neg_div, ← div_neg]
    exact div_nonneg (mul_pos p.μ_pos h1).le (by nlinarith)
  · rw [feedbackInvestment, ← h1]
    simp

-- For a solution of the equation, the feedback investment maximizes the bracket over all
-- investments, for every retention level.
theorem hjbBracket_le_feedbackInvestment {p : Params} {P : Measure Ω} {Y₁ : Ω → ℝ}
    {f : ℝ → ℝ} (hf : IsHJBSolution p P Y₁ f) {u : ℝ} (hu : 0 ≤ u) (b : FiniteRetention p)
    (A : ℝ) : hjbBracket p P Y₁ f u b A ≤ hjbBracket p P Y₁ f u b (feedbackInvestment p f u) := by
  have hmono : MonotoneOn f (Ici 0) := hf.2.2.1.monotoneOn
  rcases (hmono.derivWithin_nonneg (x := u)).lt_or_eq with h1 | h1
  · exact hjbBracket_le_of_derivWithin_pos p P Y₁ f b A h1 (iteratedDerivWithin_neg hf hu h1)
  · have h2 := iteratedDerivWithin_eq_zero hf hu h1.symm
    simp only [hjbBracket, ← h1, h2, mul_zero, add_zero, le_refl]

end Actuarial.InvestmentReinsuranceRuin
