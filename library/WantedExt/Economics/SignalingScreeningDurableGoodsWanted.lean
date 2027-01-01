/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Order.Monotone.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Signaling, screening and durable-goods monopoly

Spence job-market signaling with the Cho–Kreps intuitive criterion, Rothschild–Stiglitz
competitive insurance screening, and the Coase conjecture of Gul, Sonnenschein and Wilson.
-/

set_option autoImplicit false

namespace WantedExt.Economics.SignalingScreeningDurableGoodsWanted

/-! ## Job-market signaling -/

-- Job-market signaling model. Types 0 < θL < θH, prior prior ∈ (0, 1) on θH, and an education
-- cost c e θ that is continuous, vanishes at e = 0, is strictly increasing and unbounded in e ≥
-- 0, and satisfies single crossing: c e' θ - c e θ is strictly decreasing in θ whenever 0 ≤ e <
-- e'.
private structure SpenceModel where
  -- The low productivity.
  θL : ℝ
  -- The high productivity.
  θH : ℝ
  -- The prior probability of the high type.
  prior : ℝ
  -- The education cost c e θ.
  c : ℝ → ℝ → ℝ
  θL_pos : 0 < θL
  θL_lt_θH : θL < θH
  prior_pos : 0 < prior
  prior_lt_one : prior < 1
  c_cont : Continuous (Function.uncurry c)
  c_zero : ∀ θ, c 0 θ = 0
  c_strictMono : ∀ θ, StrictMonoOn (fun e => c e θ) (Set.Ici 0)
  c_unbounded : ∀ θ B, ∃ e, 0 ≤ e ∧ B ≤ c e θ
  singleCrossing : ∀ e e', 0 ≤ e → e < e' → StrictAnti (fun θ => c e' θ - c e θ)

namespace SpenceModel

-- Productivity of a type, true for θH and false for θL.
private def type (M : SpenceModel) (b : Bool) : ℝ :=
  if b then M.θH else M.θL

-- Competitive wage w(e) = β(e) θH + (1 - β(e)) θL.
private noncomputable def wage (M : SpenceModel) (β : ℝ → ℝ) (e : ℝ) : ℝ :=
  β e * M.θH + (1 - β e) * M.θL

-- Worker payoff w(e) - c(e, θ).
private noncomputable def payoff (M : SpenceModel) (β : ℝ → ℝ) (b : Bool) (e : ℝ) : ℝ :=
  M.wage β e - M.c e (M.type b)

-- Mixed education strategy: a Borel probability measure on education levels e ≥ 0.
private def IsMixedStrategy (σ : MeasureTheory.Measure ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure σ ∧ σ (Set.Iio 0) = 0

-- Population law of education π σ_H + (1 - π) σ_L.
private noncomputable def educationLaw (M : SpenceModel) (σ : Bool → MeasureTheory.Measure ℝ) :
    MeasureTheory.Measure ℝ :=
  ENNReal.ofReal M.prior • σ true + ENNReal.ofReal (1 - M.prior) • σ false

-- Perfect Bayesian equilibrium. Each type's strategy is a mixed strategy supported on optimal
-- education levels, and the measurable belief β is derived by Bayes' rule from the prior and
-- the strategies: ∫_E β d(π σ_H + (1 - π) σ_L) = π σ_H(E) for every Borel set E.
private def IsPBE (M : SpenceModel) (σ : Bool → MeasureTheory.Measure ℝ) (β : ℝ → ℝ) : Prop :=
  (∀ b, IsMixedStrategy (σ b)) ∧ Measurable β ∧ (∀ e, 0 ≤ β e ∧ β e ≤ 1) ∧
    (∀ b, ∀ᶠ e in MeasureTheory.ae (σ b), ∀ e', 0 ≤ e' → M.payoff β b e' ≤ M.payoff β b e) ∧
    ∀ E : Set ℝ, MeasurableSet E →
      MeasureTheory.integral ((M.educationLaw σ).restrict E) β = M.prior * (σ true E).toReal

-- Equilibrium dominance: θH - c(e, θ) < u*(θ), the equilibrium payoff of type θ (attained
-- almost surely under its strategy).
private def EqDominated (M : SpenceModel) (σ : Bool → MeasureTheory.Measure ℝ) (β : ℝ → ℝ)
    (b : Bool) (e : ℝ) : Prop :=
  ∀ᶠ e0 in MeasureTheory.ae (σ b), M.θH - M.c e (M.type b) < M.payoff β b e0

-- Surviving belief at e: concentrated on the types for which e is not equilibrium dominated,
-- unrestricted when every type finds e dominated.
private def SurvivingBelief (M : SpenceModel) (σ : Bool → MeasureTheory.Measure ℝ) (β : ℝ → ℝ)
    (e q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ (¬ (M.EqDominated σ β true e ∧ M.EqDominated σ β false e) →
    (M.EqDominated σ β true e → q = 0) ∧ (M.EqDominated σ β false e → q = 1))

-- Failure of the intuitive criterion: some level e ≥ 0 chosen with probability zero and some
-- type for which e is not equilibrium dominated strictly prefers e under every wage from a
-- surviving belief.
private def FailsIntuitive (M : SpenceModel) (σ : Bool → MeasureTheory.Measure ℝ) (β : ℝ → ℝ) :
    Prop :=
  ∃ e, 0 ≤ e ∧ σ true {e} = 0 ∧ σ false {e} = 0 ∧ ∃ b, ¬ M.EqDominated σ β b e ∧
    ∀ q, M.SurvivingBelief σ β e q → ∀ᶠ e0 in MeasureTheory.ae (σ b),
      M.payoff β b e0 < q * M.θH + (1 - q) * M.θL - M.c e (M.type b)

end SpenceModel

-- Separating profile: the two types' strategies are carried by disjoint Borel sets.
private def IsSeparating (σ : Bool → MeasureTheory.Measure ℝ) : Prop :=
  ∃ E : Set ℝ, MeasurableSet E ∧ σ true Eᶜ = 0 ∧ σ false E = 0

-- Pooling profile: both types choose the same level.
private def IsPooling (σ : Bool → MeasureTheory.Measure ℝ) : Prop :=
  ∃ e, σ true = MeasureTheory.Measure.dirac e ∧ σ false = MeasureTheory.Measure.dirac e

/-- **Spence signaling and the Cho–Kreps intuitive criterion.**

A worker has productivity $\theta_L$ or $\theta_H$, where $0<\theta_L<\theta_H$, and is of the
high type with prior probability $\pi\in(0,1)$. Education $e$ costs a type of productivity
$\theta$ the amount $c(e,\theta)$, where $c$ is jointly continuous, $c(0,\theta)=0$,
$e\mapsto c(e,\theta)$ is strictly increasing on $e\ge 0$, for every $\theta$ and every real
$B$ some $e\ge 0$ has $c(e,\theta)\ge B$, and the single-crossing condition holds:
$\theta\mapsto c(e',\theta)-c(e,\theta)$ is strictly decreasing whenever $0\le e<e'$. A belief is
a function $\beta\colon\mathbb{R}\to\mathbb{R}$; it gives the wage
$w(e)=\beta(e)\theta_H+(1-\beta(e))\theta_L$, and a type of productivity $\theta$ choosing $e$
receives $w(e)-c(e,\theta)$. A mixed strategy is a Borel probability measure on $\mathbb{R}$
giving zero mass to $(-\infty,0)$. A perfect Bayesian equilibrium is a pair of mixed strategies
$\sigma_H,\sigma_L$ and a Borel measurable belief $\beta$ with values in $[0,1]$ such that, for
each type, almost every level under its strategy gives it a payoff at least that of every level
$e'\ge 0$, and Bayes' rule holds: $\int_E\beta\,d(\pi\sigma_H+(1-\pi)\sigma_L)=\pi\sigma_H(E)$ for
every Borel set $E$. It is separating if some Borel set $E$ has $\sigma_H(\mathbb{R}\setminus
E)=0$ and $\sigma_L(E)=0$, and pooling if $\sigma_H$ and $\sigma_L$ are the point mass at one
common level. A level $e$ is equilibrium dominated for a type of productivity $\theta$ if
$\theta_H-c(e,\theta)$ is smaller than the type's payoff at almost every level under its
strategy. A surviving belief at $e$ is a number $q\in[0,1]$ such that, unless $e$ is equilibrium
dominated for both types, $q=0$ when $e$ is equilibrium dominated for the high type and $q=1$
when it is for the low type. An equilibrium fails the intuitive criterion if there are a level
$e\ge 0$ with $\sigma_H(\lbrace e\rbrace)=\sigma_L(\lbrace e\rbrace)=0$ and a type for which $e$
is not equilibrium dominated such that, for every surviving belief $q$ at $e$, the type's payoff
at almost every level under its strategy is smaller than $q\theta_H+(1-q)\theta_L-c(e,\theta)$
for its productivity $\theta$; otherwise it satisfies the intuitive criterion.

Spence (1973, Section 5; not read; unverified) states that the signaling model has a continuum of
equilibria, and Cho and Kreps (1987, Section IV.3 and Section V, Case A; not read; unverified) state
that with two types the intuitive criterion selects the least-cost separating equilibrium.

The statement to prove here:

1. (Multiplicity.) There are $e_1<e_2$ such that for every $e\in[e_1,e_2]$ there is a separating
   perfect Bayesian equilibrium in which $\sigma_H$ is the point mass at $e$ and $\sigma_L$ is
   the point mass at $0$; and there is a pooling perfect Bayesian equilibrium.
2. (Selection.) Let $e^*>0$ satisfy $c(e^*,\theta_L)=\theta_H-\theta_L$. There is a perfect
   Bayesian equilibrium satisfying the intuitive criterion in which $\sigma_L$ is the point mass
   at $0$, $\sigma_H$ is the point mass at $e^*$, $\beta(0)=0$ and $\beta(e^*)=1$; and every
   perfect Bayesian equilibrium satisfying the intuitive criterion has these four properties.

Sources: Michael Spence, *Job Market Signaling*, *The Quarterly Journal of Economics*
87(3):355–374, 1973, https://doi.org/10.2307/1882010, Section 5 (the continuum of signaling
equilibria) (not read; unverified). In-Koo Cho and David M. Kreps, *Signaling Games and Stable
Equilibria*, *The Quarterly Journal of Economics* 102(2):179–221, 1987,
https://doi.org/10.2307/1885060, Section IV.3 (equilibrium dominance and the intuitive
criterion) and Section V, Case A (two types) (not read; unverified).
-/
public theorem_wanted spence_cho_kreps_intuitive_criterion (M : SpenceModel) :
    (∃ e1 e2 : ℝ, e1 < e2 ∧ ∀ e ∈ Set.Icc e1 e2, ∃ σ β, M.IsPBE σ β ∧ IsSeparating σ ∧
      σ true = MeasureTheory.Measure.dirac e ∧ σ false = MeasureTheory.Measure.dirac 0) ∧
    (∃ σ β, M.IsPBE σ β ∧ IsPooling σ) ∧
    ∀ estar, 0 < estar → M.c estar M.θL = M.θH - M.θL →
      (∃ σ β, M.IsPBE σ β ∧ ¬ M.FailsIntuitive σ β ∧ σ false = MeasureTheory.Measure.dirac 0 ∧
        σ true = MeasureTheory.Measure.dirac estar ∧ β 0 = 0 ∧ β estar = 1) ∧
      ∀ σ β, M.IsPBE σ β → ¬ M.FailsIntuitive σ β →
        σ false = MeasureTheory.Measure.dirac 0 ∧ σ true = MeasureTheory.Measure.dirac estar ∧
          β 0 = 0 ∧ β estar = 1

/-! ## Competitive insurance screening -/

-- Competitive insurance screening model. Wealth W, loss d ∈ (0, W), loss probabilities 0 < pL <
-- pH < 1, and a strictly increasing, strictly concave utility u; the fraction λ of high-risk
-- individuals is a separate parameter.
private structure InsuranceModel where
  -- Initial wealth.
  W : ℝ
  -- The loss.
  d : ℝ
  -- The low loss probability.
  pL : ℝ
  -- The high loss probability.
  pH : ℝ
  -- The common utility.
  u : ℝ → ℝ
  d_pos : 0 < d
  d_lt : d < W
  pL_pos : 0 < pL
  pL_lt_pH : pL < pH
  pH_lt_one : pH < 1
  u_strictMono : StrictMono u
  u_strictConcave : StrictConcaveOn ℝ Set.univ u

-- Expected profit Π(p, α) = (1 - p) α₁ - p α₂ of a contract (premium α₁, net payment α₂ after a
-- loss).
private noncomputable def profit (p : ℝ) (α : ℝ × ℝ) : ℝ :=
  (1 - p) * α.1 - p * α.2

namespace InsuranceModel

-- Expected utility V(p, α) = (1 - p) u(W - α₁) + p u(W - d + α₂).
private noncomputable def V (M : InsuranceModel) (p : ℝ) (α : ℝ × ℝ) : ℝ :=
  (1 - p) * M.u (M.W - α.1) + p * M.u (M.W - M.d + α.2)

open Classical in
-- Entrant's expected profit from offering β against the menu (αL, αH): each type buys β exactly
-- when it strictly prefers β to its own contract.
private noncomputable def entrantProfit (M : InsuranceModel) (lam : ℝ) (αL αH β : ℝ × ℝ) : ℝ :=
  (if M.V M.pH αH < M.V M.pH β then lam * profit M.pH β else 0) +
    (if M.V M.pL αL < M.V M.pL β then (1 - lam) * profit M.pL β else 0)

-- Rothschild–Stiglitz equilibrium. Each type weakly prefers its own contract, no contract in
-- the menu makes negative expected profit given who buys it, and no outside contract would make
-- strictly positive expected profit.
private def IsEquilibrium (M : InsuranceModel) (lam : ℝ) (αL αH : ℝ × ℝ) : Prop :=
  M.V M.pL αH ≤ M.V M.pL αL ∧ M.V M.pH αL ≤ M.V M.pH αH ∧
    (αL = αH → 0 ≤ lam * profit M.pH αH + (1 - lam) * profit M.pL αL) ∧
    (αL ≠ αH → 0 ≤ profit M.pL αL ∧ 0 ≤ profit M.pH αH) ∧
    ∀ β, M.entrantProfit lam αL αH β ≤ 0

-- High-risk full insurance at fair odds: premium pH d, net payment d - pH d, wealth W - pH d in
-- both states.
private def fullInsuranceH (M : InsuranceModel) : ℝ × ℝ :=
  (M.pH * M.d, M.d - M.pH * M.d)

-- Low-risk candidate contract: maximizes V(pL, ·) on Π(pL, α) = 0 subject to V(pH, α) ≤ V(pH,
-- αH).
private def IsLowContract (M : InsuranceModel) (α : ℝ × ℝ) : Prop :=
  profit M.pL α = 0 ∧ M.V M.pH α ≤ M.V M.pH M.fullInsuranceH ∧
    ∀ α', profit M.pL α' = 0 → M.V M.pH α' ≤ M.V M.pH M.fullInsuranceH →
      M.V M.pL α' ≤ M.V M.pL α

end InsuranceModel

/-- **Rothschild–Stiglitz competitive insurance screening theorem.**

Each individual has wealth $W$ and suffers the loss $d$, $0<d<W$, with probability $p_L$ or
$p_H$, where $0<p_L<p_H<1$, and all individuals have the same strictly increasing, strictly
concave utility $u$. A contract $\alpha=(\alpha_1,\alpha_2)\in\mathbb{R}^2$ consists of a premium
$\alpha_1$ and a net payment $\alpha_2$ after a loss, with expected utility and expected profit
$$V(p,\alpha)=(1-p)u(W-\alpha_1)+p\,u(W-d+\alpha_2),\qquad\Pi(p,\alpha)=(1-p)\alpha_1-p\alpha_2.$$
Let $\lambda$ be the fraction of high-risk individuals. A pair $(\alpha_L,\alpha_H)$, the
contracts bought by the low-risk and the high-risk individuals, is an equilibrium if
$V(p_L,\alpha_H)\le V(p_L,\alpha_L)$ and $V(p_H,\alpha_L)\le V(p_H,\alpha_H)$; if
$\alpha_L=\alpha_H$ then $\lambda\Pi(p_H,\alpha_H)+(1-\lambda)\Pi(p_L,\alpha_L)\ge 0$; if
$\alpha_L\ne\alpha_H$ then $\Pi(p_L,\alpha_L)\ge 0$ and $\Pi(p_H,\alpha_H)\ge 0$; and no contract
$\beta$ earns strictly positive expected profit when offered in addition, where $\beta$ earns
$\lambda\Pi(p_H,\beta)$ if $V(p_H,\beta)>V(p_H,\alpha_H)$ (and $0$ otherwise) plus
$(1-\lambda)\Pi(p_L,\beta)$ if $V(p_L,\beta)>V(p_L,\alpha_L)$ (and $0$ otherwise). Let
$\alpha_H^*=(p_Hd,\,d-p_Hd)$, full insurance at the high-risk odds. A low-risk candidate is a
contract $\alpha$ with $\Pi(p_L,\alpha)=0$ and $V(p_H,\alpha)\le V(p_H,\alpha_H^*)$ that
maximizes $V(p_L,\cdot)$ among all such contracts.

Rothschild and Stiglitz (1976, Section I.6; not read; unverified) state that with two classes
of customers no equilibrium pools them, that in an equilibrium the high-risk customers are
fully insured and the low-risk customers partially insured, and that an equilibrium may fail to
exist; Mas-Colell, Whinston and Green (1995, Section 13.D, pp. 460–467, Lemma 13.D.2 and
Proposition 13.D.2; not read; unverified) state these results with strictly profitable
deviations.

The statement to prove here:

1. (The candidate.) There is exactly one low-risk candidate.
2. (No pooling.) For $0<\lambda<1$, every equilibrium has $\alpha_L\ne\alpha_H$.
3. (Uniqueness of the outcome.) For $0<\lambda<1$, every equilibrium has $\alpha_H=\alpha_H^*$,
   and $\alpha_L$ is a low-risk candidate with $0<\alpha_{L,1}+\alpha_{L,2}<d$, so that the
   low-risk individuals are only partially insured.
4. (Existence.) For $0<\lambda<1$ and a low-risk candidate $\alpha_L$, the pair
   $(\alpha_L,\alpha_H^*)$ is an equilibrium if and only if every contract $\alpha$ with
   $\alpha_1+\alpha_2\ge 0$ and $V(p_L,\alpha)>V(p_L,\alpha_L)$ has
   $\Pi(\lambda p_H+(1-\lambda)p_L,\alpha)\le 0$.
5. (Non-existence.) There is $\lambda_0\in(0,1)$ such that no equilibrium exists for any
   $\lambda\in(0,\lambda_0)$.

Item 4 is false without the condition $\alpha_1+\alpha_2\ge 0$. A contract with
$\alpha_1+\alpha_2<0$ widens the gap between the wealth without and with a loss. It can attract
the low-risk individuals only and make a loss on them, so that it upsets no equilibrium, and still
have $\Pi(\lambda p_H+(1-\lambda)p_L,\alpha)>0$. An example is $\alpha=(-5,-11)$ for $W=32$,
$d=16$, $p_L=1/4$, $p_H=1/2$, $\lambda=1/2$ and $u(x)=-(199/200)^x$.

Sources: Michael Rothschild and Joseph Stiglitz, *Equilibrium in Competitive Insurance Markets:
An Essay on the Economics of Imperfect Information*, *The Quarterly Journal of Economics*
90(4):629–649, 1976, https://doi.org/10.2307/1885326, Section I.6 (equilibrium with two classes
of customers) (not read; unverified); their Section I.4 defines equilibrium with nonnegative
rather than strictly positive deviation profit. Andreu Mas-Colell, Michael D. Whinston and Jerry
R. Green, *Microeconomic Theory*, Oxford University Press, 1995, ISBN 978-0-19-507340-9,
Section 13.D, pp. 460–467, Lemma 13.D.2 and Proposition 13.D.2 (the strictly profitable
deviation form) (not read; unverified).
-/
public theorem_wanted rothschild_stiglitz_screening (M : InsuranceModel) :
    (∃! α, M.IsLowContract α) ∧
    (∀ lam αL αH, 0 < lam → lam < 1 → M.IsEquilibrium lam αL αH → αL ≠ αH) ∧
    (∀ lam αL αH, 0 < lam → lam < 1 → M.IsEquilibrium lam αL αH →
      αH = M.fullInsuranceH ∧ M.IsLowContract αL ∧ 0 < αL.1 + αL.2 ∧ αL.1 + αL.2 < M.d) ∧
    (∀ lam αL, 0 < lam → lam < 1 → M.IsLowContract αL →
      (M.IsEquilibrium lam αL M.fullInsuranceH ↔
        ∀ α, 0 ≤ α.1 + α.2 → M.V M.pL αL < M.V M.pL α →
          profit (lam * M.pH + (1 - lam) * M.pL) α ≤ 0)) ∧
    ∃ lam0, 0 < lam0 ∧ lam0 < 1 ∧
      ∀ lam, 0 < lam → lam < lam0 → ∀ αL αH, ¬ M.IsEquilibrium lam αL αH

/-! ## Durable-goods monopoly -/

-- Durable-goods monopoly model. Unit cost c ≥ 0, valuations distributed by F on [vlo, vhi] with
-- c ≤ vlo < vhi (F continuous, nondecreasing on ℝ, strictly increasing on [vlo, vhi], 0 below
-- vlo and 1 above vhi), and interest rate ρ > 0.
private structure DurableMonopolyModel where
  -- The unit cost.
  c : ℝ
  -- The lowest valuation.
  vlo : ℝ
  -- The highest valuation.
  vhi : ℝ
  -- The valuation distribution function.
  F : ℝ → ℝ
  -- The interest rate.
  ρ : ℝ
  c_nonneg : 0 ≤ c
  c_le : c ≤ vlo
  vlo_lt : vlo < vhi
  F_cont : Continuous F
  F_mono : Monotone F
  F_strictMonoOn : StrictMonoOn F (Set.Icc vlo vhi)
  F_eq_zero : ∀ v, v ≤ vlo → F v = 0
  F_eq_one : ∀ v, vhi ≤ v → F v = 1
  ρ_pos : 0 < ρ

namespace DurableMonopolyModel

-- Per-period discount factor δ = exp(-ρ z).
private noncomputable def discount (M : DurableMonopolyModel) (z : ℝ) : ℝ :=
  Real.exp (-(M.ρ * z))

-- Remaining-buyer cutoff after a price history (newest price first): buyers with valuation
-- below the cutoff remain; facing price p after history h, the remaining buyers with valuation
-- at least k h p buy.
private def cutoff (M : DurableMonopolyModel) (k : List ℝ → ℝ → ℝ) : List ℝ → ℝ
  | [] => M.vhi
  | p :: h => min (cutoff M k h) (k h p)

-- Price path generated by the seller's strategy σ from history h.
private def pricePath (σ : List ℝ → ℝ) (h : List ℝ) : ℕ → List ℝ
  | 0 => h
  | t + 1 => σ (pricePath σ h t) :: pricePath σ h t

-- Seller's discounted profit from history h: Σ δᵗ (pₜ - c) times the mass sold in period t.
private noncomputable def sellerProfit (M : DurableMonopolyModel) (z : ℝ) (σ : List ℝ → ℝ)
    (k : List ℝ → ℝ → ℝ) (h : List ℝ) : ℝ :=
  ∑' t, M.discount z ^ t * (σ (pricePath σ h t) - M.c) *
    (M.F (M.cutoff k (pricePath σ h t)) - M.F (M.cutoff k (pricePath σ h (t + 1))))

open Classical in
-- Buyer's continuation value from history h under the profile: the discounted surplus δ^(t+1)
-- (v - pₜ) at the first future period t at which a buyer of valuation v buys.
private noncomputable def buyerContinuation (M : DurableMonopolyModel) (z : ℝ) (σ : List ℝ → ℝ)
    (k : List ℝ → ℝ → ℝ) (h : List ℝ) (v : ℝ) : ℝ :=
  ∑' t, if k (pricePath σ h t) (σ (pricePath σ h t)) ≤ v ∧
      ∀ s < t, v < k (pricePath σ h s) (σ (pricePath σ h s)) then
    M.discount z ^ (t + 1) * (v - σ (pricePath σ h t)) else 0

-- Subgame-perfect equilibrium with period length z: after every history the seller's strategy
-- is optimal; a buyer valuation that buys finds buying now weakly better than waiting and than
-- never buying, so it pays at most its value; a valuation that waits finds waiting weakly better.
-- On a tie a buyer may do either.
private def IsSPE (M : DurableMonopolyModel) (z : ℝ) (σ : List ℝ → ℝ) (k : List ℝ → ℝ → ℝ) :
    Prop :=
  (∀ h σ', M.sellerProfit z σ' k h ≤ M.sellerProfit z σ k h) ∧
    ∀ h p v, v ∈ Set.Icc M.vlo M.vhi →
      (k h p ≤ v → p ≤ v ∧ M.buyerContinuation z σ k (p :: h) v ≤ v - p) ∧
      (v < k h p → v - p ≤ M.buyerContinuation z σ k (p :: h) v)

-- Stationary buyers: the remaining buyers' purchase decision depends only on the current price.
private def IsStationary (M : DurableMonopolyModel) (k : List ℝ → ℝ → ℝ) : Prop :=
  ∃ R : ℝ → ℝ, ∀ h p, ∀ v ∈ Set.Icc M.vlo M.vhi, v < M.cutoff k h →
    (k h p ≤ v ↔ R p ≤ v)

-- Lipschitz condition at vlo: F v ≥ (v - vlo) / L on [vlo, vlo + η].
private def LipschitzAtLow (M : DurableMonopolyModel) : Prop :=
  ∃ L, 0 < L ∧ ∃ η, 0 < η ∧ η ≤ M.vhi - M.vlo ∧
    ∀ v ∈ Set.Icc M.vlo (M.vlo + η), (v - M.vlo) / L ≤ M.F v

end DurableMonopolyModel

/-- **Coase conjecture for a durable-goods monopolist.**

A seller with unit cost $c\ge 0$ faces buyers of total mass one whose valuations have
distribution function $F$, where $c\le\underline v<\bar v$, $F$ is continuous and nondecreasing
on $\mathbb{R}$, strictly increasing on $[\underline v,\bar v]$, $F(v)=0$ for $v\le\underline v$
and $F(v)=1$ for $v\ge\bar v$; the interest rate is $\rho>0$. With period length $z>0$ the
discount factor is $\delta=e^{-\rho z}$. A seller strategy $\sigma$ names a price after every
price history, and a buyer rule $k$ names, after every price history $h$ and current price $p$,
a threshold $k(h,p)$: the remaining buyers with valuation at least $k(h,p)$ buy. The remaining
buyers after a history are those with valuation below a cutoff, which is $\bar v$ after the empty
history and $\min(\text{cutoff after }h,\,k(h,p))$ after $h$ followed by $p$. From a history,
the seller's profit is $\sum_{t\ge 0}\delta^t(p_t-c)$ times the mass $F$ of valuations between
the cutoffs before and after period $t$, where $p_0,p_1,\dots$ are the prices that $\sigma$
generates from that history. The continuation value of a buyer with valuation $v$ after a
history is $\delta^{t+1}(v-p_t)$ for the first $t$ at which $v\ge k$ along the prices generated
from that history, and $0$ if there is none. A pair $(\sigma,k)$ is a subgame-perfect
equilibrium if after every history no seller strategy gives a higher profit against $k$, and for
every history $h$, price $p$ and valuation $v\in[\underline v,\bar v]$, a buyer with $v\ge k(h,p)$
weakly prefers buying now, receiving $v-p$, both to her continuation value after $h$ followed by
$p$ and to never buying, so that $v\ge p$, while a buyer with $v<k(h,p)$ weakly prefers that
continuation value; an indifferent buyer may do either. The buyers are stationary if there is a
function $R$ of the price alone such that, after every history $h$ and price $p$, every
$v\in[\underline v,\bar v]$ below the cutoff after $h$ has $v\ge k(h,p)$ exactly when
$v\ge R(p)$. The distribution satisfies the Lipschitz condition at $\underline v$ if there are
$L>0$ and $\eta\in(0,\bar v-\underline v]$ with $F(v)\ge(v-\underline v)/L$ for every
$v\in[\underline v,\underline v+\eta]$.

Gul, Sonnenschein and Wilson (1986, Section 3, Theorem 1 and its corollary, the remark opening
Section 4, and Section 5, Theorem 3 and footnote 14; not read; unverified) state that, as the period
length shrinks, the monopolist's initial price tends to the lowest valuation in the gap case, and to
cost in the no-gap case with stationary buyers.

The statement to prove here:

1. (Gap case.) Suppose $c<\underline v$ and the Lipschitz condition at $\underline v$. For every
   $z>0$, the buyers are stationary in every subgame-perfect equilibrium; and for every
   $\varepsilon>0$ there is $\bar z>0$ such that for every $z\in(0,\bar z)$ the seller's initial
   price in every subgame-perfect equilibrium is less than $\underline v+\varepsilon$.
2. (No-gap case.) Suppose $c=\underline v$ and the Lipschitz condition at $\underline v$. For
   every $\varepsilon>0$ there is $\bar z>0$ such that for every $z\in(0,\bar z)$ the seller's
   initial price in every subgame-perfect equilibrium with stationary buyers is less than
   $c+\varepsilon$.

Source: Faruk Gul, Hugo Sonnenschein, and Robert Wilson, *Foundations of dynamic monopoly and the
Coase conjecture*, *Journal of Economic Theory* 39(1):155–190, 1986,
https://doi.org/10.1016/0022-0531(86)90024-4, Section 3, Theorem 1 and its corollary, and the
remark opening Section 4 (gap case), and Section 5, Theorem 3 and footnote 14 (no-gap case)
(not read; unverified).
-/
public theorem_wanted coase_conjecture (M : DurableMonopolyModel) :
    (M.c < M.vlo → M.LipschitzAtLow →
      (∀ z, 0 < z → ∀ σ k, M.IsSPE z σ k → M.IsStationary k) ∧
      ∀ ε, 0 < ε → ∃ zbar, 0 < zbar ∧ ∀ z, 0 < z → z < zbar →
        ∀ σ k, M.IsSPE z σ k → σ [] < M.vlo + ε) ∧
    (M.c = M.vlo → M.LipschitzAtLow →
      ∀ ε, 0 < ε → ∃ zbar, 0 < zbar ∧ ∀ z, 0 < z → z < zbar →
        ∀ σ k, M.IsSPE z σ k → M.IsStationary k → σ [] < M.c + ε)

end WantedExt.Economics.SignalingScreeningDurableGoodsWanted
