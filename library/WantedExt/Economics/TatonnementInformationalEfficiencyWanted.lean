/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Consumer.BudgetSet
public import Domains.Economics.ExchangeEquilibriumExistence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Tâtonnement and informational efficiency

Statements of Scarf's global instability example for Walrasian tâtonnement, Uzawa's
equivalence of Walras's existence theorem with Brouwer's fixed point theorem, the
Grossman–Stiglitz impossibility of informationally efficient markets, and the Milgrom–Stokey
no-trade theorem.
-/

set_option autoImplicit false

namespace WantedExt.Economics.TatonnementInformationalEfficiencyWanted

open MeasureTheory ProbabilityTheory Topology Filter
open MathlibExt.Economics.Consumer (budgetSet)
open MathlibExt.Economics.ExchangeEquilibriumExistence (priceSimplex)
open scoped ENNReal NNReal Matrix

noncomputable section

-- The open orthant of ℝ³.
private def positiveOrthant3 : Set (Fin 3 → ℝ) := {p | ∀ i, 0 < p i}

-- Scarf's aggregate excess demand, indices modulo 3.
private def scarfExcessDemand (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => p i / (p i + p (i + 1)) + p (i - 1) / (p (i - 1) + p i) - 1

-- Consumer i's Leontief utility.
private def scarfUtility (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := min (x i) (x (i + 1))

-- Consumer i's demand.
private def scarfDemand (p : Fin 3 → ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  fun j => if j = i ∨ j = i + 1 then p i / (p i + p (i + 1)) else 0

/-- **Scarf's global instability of Walrasian tâtonnement.** Consider three commodities and three
consumers, indices taken modulo $3$. Consumer $i$ owns one unit of commodity $i$ and has the
Leontief utility $u_i(x) = \min(x_i, x_{i+1})$, so at prices $p \in \mathbb{R}^3_{++}$ the
budget set is $\{x \in \mathbb{R}^3_+ : p \cdot x \le p_i\}$. Let $d_i(p)$ be the bundle with
$p_i / (p_i + p_{i+1})$ units of each of commodities $i$ and $i + 1$ and nothing of the third,
and let $Z_i(p) = p_i / (p_i + p_{i+1}) + p_{i-1} / (p_{i-1} + p_i) - 1$. Scarf (1960,
Section 3, the first example; not read; unverified) states that in this economy the
tâtonnement does not converge to an equilibrium from initial prices off the equilibrium ray.
The statement to prove here:

1. $d_i(p)$ lies in the budget set and is the unique maximizer of $u_i$ on it, and
   $Z(p) = \sum_i (d_i(p) - e_i)$, where $e_i$ is the $i$-th unit vector;
2. $Z$ is smooth on $\mathbb{R}^3_{++}$, homogeneous of degree zero, and satisfies Walras's law
   $p \cdot Z(p) = 0$;
3. $Z(p) = 0$ exactly when $p_1 = p_2 = p_3$;
4. from every $p(0) \in \mathbb{R}^3_{++}$ off the equilibrium ray, the tâtonnement
   $\dot{p} = Z(p)$ has a unique solution on $[0, \infty)$ staying in $\mathbb{R}^3_{++}$; it
   keeps $\lVert p \rVert^2$ and $p_1 p_2 p_3$ constant, stays at squared Euclidean distance at
   least some $\delta > 0$ from every point $(c, c, c)$, and does not converge to an
   equilibrium price.

Source: Herbert Scarf, *Some Examples of Global Instability of the Competitive Equilibrium*,
International Economic Review 1(3):157–172, 1960, https://doi.org/10.2307/2556215, Section 3,
the first example, three consumers with Leontief utilities (not read; unverified). -/
public theorem_wanted scarf_global_instability_tatonnement :
    (∀ p ∈ positiveOrthant3, ∀ i, scarfDemand p i ∈ budgetSet (Set.Ici 0) p (p i) ∧
      ∀ x ∈ budgetSet (Set.Ici 0) p (p i),
        scarfUtility i x ≤ scarfUtility i (scarfDemand p i) ∧
        (scarfUtility i (scarfDemand p i) ≤ scarfUtility i x → x = scarfDemand p i)) ∧
    (∀ p ∈ positiveOrthant3,
      scarfExcessDemand p = ∑ i, (scarfDemand p i - Pi.single i (1 : ℝ))) ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) scarfExcessDemand positiveOrthant3 ∧
    (∀ p ∈ positiveOrthant3, ∀ c : ℝ, 0 < c → scarfExcessDemand (c • p) = scarfExcessDemand p) ∧
    (∀ p ∈ positiveOrthant3, p ⬝ᵥ scarfExcessDemand p = 0) ∧
    (∀ p ∈ positiveOrthant3, scarfExcessDemand p = 0 ↔ p 0 = p 1 ∧ p 1 = p 2) ∧
    ∀ p₀ ∈ positiveOrthant3, ¬ (p₀ 0 = p₀ 1 ∧ p₀ 1 = p₀ 2) →
      ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = p₀ ∧ (∀ t, 0 ≤ t → γ t ∈ positiveOrthant3) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt γ (scarfExcessDemand (γ t)) (Set.Ici 0) t) ∧
        (∀ γ' : ℝ → Fin 3 → ℝ, γ' 0 = p₀ → (∀ t, 0 ≤ t → γ' t ∈ positiveOrthant3) →
          (∀ t, 0 ≤ t → HasDerivWithinAt γ' (scarfExcessDemand (γ' t)) (Set.Ici 0) t) →
          ∀ t, 0 ≤ t → γ' t = γ t) ∧
        (∀ t, 0 ≤ t → ∑ i, γ t i ^ 2 = ∑ i, p₀ i ^ 2) ∧
        (∀ t, 0 ≤ t → ∏ i, γ t i = ∏ i, p₀ i) ∧
        (∃ δ > (0 : ℝ), ∀ t, 0 ≤ t → ∀ c : ℝ, δ ≤ ∑ i, (γ t i - c) ^ 2) ∧
        ¬ ∃ q ∈ positiveOrthant3, scarfExcessDemand q = 0 ∧ Tendsto γ atTop (𝓝 q)

-- Walras's existence theorem on the price simplex of ℝⁿ.
private def WalrasExistence (n : ℕ) : Prop :=
  ∀ Z : (Fin n → ℝ) → Fin n → ℝ, ContinuousOn Z (priceSimplex (Fin n)) →
    (∀ p ∈ priceSimplex (Fin n), p ⬝ᵥ Z p = 0) → ∃ p ∈ priceSimplex (Fin n), Z p ≤ 0

-- Brouwer's fixed point theorem on the price simplex of ℝⁿ.
private def BrouwerFixedPoint (n : ℕ) : Prop :=
  ∀ f : (Fin n → ℝ) → Fin n → ℝ, ContinuousOn f (priceSimplex (Fin n)) →
    Set.MapsTo f (priceSimplex (Fin n)) (priceSimplex (Fin n)) →
      ∃ p ∈ priceSimplex (Fin n), f p = p

/-- **Uzawa's equivalence of Walras's existence theorem and Brouwer's fixed point theorem.**
For $n \ge 1$ let $\Delta = \{p \in \mathbb{R}^n_+ : \sum_i p_i = 1\}$ be the price simplex. Let
$(\mathrm{W}_n)$ be the proposition that every continuous $Z \colon \Delta \to \mathbb{R}^n$
satisfying Walras's law $p \cdot Z(p) = 0$ on $\Delta$ has some $p^* \in \Delta$ with
$Z(p^*) \le 0$ coordinatewise, and let $(\mathrm{B}_n)$ be the proposition that every
continuous $f \colon \Delta \to \Delta$ has a fixed point. Uzawa (1962, the theorem of the
paper; not read; unverified) states that Walras's existence theorem and Brouwer's fixed point
theorem are equivalent. The statement to prove here: $(\mathrm{W}_n)$ holds if and only if
$(\mathrm{B}_n)$ holds; moreover, if $Z$ satisfies Walras's law on $\Delta$ and
$p^* \in \Delta$ has $Z(p^*) \le 0$, then $Z_i(p^*) = 0$ whenever $p^*_i > 0$.

Source: Hirofumi Uzawa, *Walras's Existence Theorem and Brouwer's Fixed-Point Theorem*, The
Economic Studies Quarterly 13(1):59–62, 1962; reprinted in Preference, Production, and Capital,
Cambridge University Press, 1989, pp. 175–178, https://doi.org/10.1017/cbo9780511664496.013,
the theorem of the paper and its proof by the two reductions (not read; unverified). -/
public theorem_wanted uzawa_walrasExistence_iff_brouwer (n : ℕ) (hn : 1 ≤ n) :
    (WalrasExistence n ↔ BrouwerFixedPoint n) ∧
      ∀ Z : (Fin n → ℝ) → Fin n → ℝ, (∀ p ∈ priceSimplex (Fin n), p ⬝ᵥ Z p = 0) →
        ∀ p ∈ priceSimplex (Fin n), Z p ≤ 0 → ∀ i, 0 < p i → Z p i = 0

-- The expected exponential loss of final wealth W.
private def expLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : ℝ) (W : Ω → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (-(a * W ω))) ∂P

-- The loss of an informed trader using demand rule D under price rule priceFn.
private def gsInformedLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θ ε xs : Ω → ℝ)
    (a c W₀ : ℝ) (priceFn D : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  expLoss P a fun ω => W₀ + (θ ω + ε ω - priceFn (θ ω, xs ω)) *
    D (θ ω, priceFn (θ ω, xs ω)) - c

-- The loss of an uninformed trader using demand rule D under price rule priceFn.
private def gsUninformedLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θ ε xs : Ω → ℝ)
    (a W₀ : ℝ) (priceFn : ℝ × ℝ → ℝ) (D : ℝ → ℝ) : ℝ≥0∞ :=
  expLoss P a fun ω => W₀ + (θ ω + ε ω - priceFn (θ ω, xs ω)) * D (priceFn (θ ω, xs ω))

-- The conditional loss of holding d units bought at price p under payoff law ν.
private def gsCondLoss (ν : Measure ℝ) (a W₀ p d : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp (-(a * (W₀ + (u - p) * d)))) ∂ν

-- A rational expectations equilibrium of the Grossman–Stiglitz market with fraction lam informed.
private def IsGSRationalExpectationsEquilibrium {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (θ ε xs : Ω → ℝ) (θbar : ℝ) (vε : ℝ≥0) (a c W₀ lam : ℝ)
    (priceFn demI : ℝ × ℝ → ℝ) (demU : ℝ → ℝ) : Prop :=
  Measurable priceFn ∧ Measurable demI ∧ Measurable demU ∧
    (∀ th x : ℝ, lam * demI (th, priceFn (th, x)) + (1 - lam) * demU (priceFn (th, x)) = x) ∧
    (∀ D : ℝ × ℝ → ℝ, Measurable D →
      gsInformedLoss P θ ε xs a c W₀ priceFn demI ≤ gsInformedLoss P θ ε xs a c W₀ priceFn D) ∧
    (∀ D : ℝ → ℝ, Measurable D →
      gsUninformedLoss P θ ε xs a W₀ priceFn demU ≤ gsUninformedLoss P θ ε xs a W₀ priceFn D) ∧
    (∀ᵐ q ∂(P.map fun ω => (θ ω, priceFn (θ ω, xs ω))),
      condDistrib (fun ω => θ ω + ε ω) (fun ω => (θ ω, priceFn (θ ω, xs ω))) P q =
        gaussianReal q.1 vε) ∧
    (∀ th p d : ℝ, gsCondLoss (gaussianReal th vε) a (W₀ - c) p (demI (th, p)) ≤
      gsCondLoss (gaussianReal th vε) a (W₀ - c) p d) ∧
    ∃ (mU : ℝ → ℝ) (vU : ℝ≥0), (∃ c₀ c₁ : ℝ, ∀ p, mU p = c₀ + c₁ * p) ∧
      (lam = 0 → ∀ p, mU p = θbar) ∧
      (∀ᵐ p ∂(P.map fun ω => priceFn (θ ω, xs ω)),
        condDistrib (fun ω => θ ω + ε ω) (fun ω => priceFn (θ ω, xs ω)) P p =
          gaussianReal (mU p) vU) ∧
      ∀ p d : ℝ, gsCondLoss (gaussianReal (mU p) vU) a W₀ p (demU p) ≤
        gsCondLoss (gaussianReal (mU p) vU) a W₀ p d

-- The conditional variance of f given the σ-algebra m.
private def condVariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ)
    (m : MeasurableSpace Ω) : Ω → ℝ :=
  condExp m P fun ω => (f ω - condExp m P f ω) ^ 2

-- The closed-form conditional variance of the payoff given w_lam.
private def gsCondVar (a vθ vε vx lam : ℝ) : ℝ :=
  if lam = 0 then vθ + vε
  else vε + vθ * (a * vε / lam) ^ 2 * vx / (vθ + (a * vε / lam) ^ 2 * vx)

-- The ratio γ(lam) of informed to uninformed expected utility.
private def gsGamma (a c vθ vε vx lam : ℝ) : ℝ :=
  Real.exp (a * c) * Real.exp (Real.log (vε / gsCondVar a vθ vε vx lam) / 2)

-- An overall equilibrium fraction of informed traders.
private def IsGSOverallEquilibrium (γ : ℝ → ℝ) (lam : ℝ) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < lam → lam < 1 → γ lam = 1) ∧ (lam = 0 → 1 ≤ γ 0) ∧
    (lam = 1 → γ 1 ≤ 1)

/-- **Grossman–Stiglitz impossibility of informationally efficient markets.** Let
$\theta \sim N(\bar\theta, \sigma_\theta^2)$, $\varepsilon \sim N(0, \sigma_\varepsilon^2)$ and
the per-capita supply $x \sim N(\bar{x}, \sigma_x^2)$ be random variables on a probability
space, with $\theta$ independent of $\varepsilon$ and $(\theta, \varepsilon)$ independent of
$x$, where $\sigma_\theta^2 > 0$, $\sigma_\varepsilon^2 > 0$ and $\sigma_x^2 \ge 0$; the risky
payoff is $u = \theta + \varepsilon$. Traders have initial wealth $W_0$ and utility
$V(W) = -e^{-aW}$ with $a > 0$; informed traders pay $c > 0$ to observe $\theta$. For
$\lambda \in (0, 1]$ put $w_\lambda = \theta - (a \sigma_\varepsilon^2 / \lambda)(x - \bar{x})$
and $k = a \sigma_\varepsilon^2 / \lambda$. For a price rule $P(\theta, x)$ and demand rules,
the final wealth is $W_I = W_0 + (u - P) D_I(\theta, P) - c$ for an informed trader and
$W_U = W_0 + (u - P) D_U(P)$ for an uninformed one. A rational expectations equilibrium with a
fraction $\lambda$ of informed traders is a measurable price rule $P(\theta, x)$ with measurable
demand rules $D_I(\theta, p)$ and $D_U(p)$ such that: the market clears,
$\lambda D_I(\theta, P(\theta, x)) + (1 - \lambda) D_U(P(\theta, x)) = x$ for every
$(\theta, x)$; each demand rule minimizes the ex ante loss $\mathbb{E}[e^{-aW}]$ among
measurable rules on the same observations; the conditional law of $u$ given $(\theta, P)$ is
$N(\theta, \sigma_\varepsilon^2)$ almost surely, and for every $(\theta, p)$ the demand
$D_I(\theta, p)$ minimizes $\int e^{-a(W_0 - c + (u - p) d)} \, dN(\theta,
\sigma_\varepsilon^2)(u)$ over $d \in \mathbb{R}$; and there are an affine $m(p) = c_0 + c_1 p$,
equal to $\bar\theta$ when $\lambda = 0$, and $v \ge 0$ such that the conditional law of $u$
given $P$ is $N(m(p), v)$ almost surely and $D_U(p)$ minimizes
$\int e^{-a(W_0 + (u - p) d)} \, dN(m(p), v)(u)$ over $d$, for every $p$. The conditional
variance is $\operatorname{Var}(f \mid \mathcal{G}) = \mathbb{E}[(f - \mathbb{E}[f \mid
\mathcal{G}])^2 \mid \mathcal{G}]$. Let
$V(\lambda) = \sigma_\varepsilon^2 + \sigma_\theta^2 k^2 \sigma_x^2 / (\sigma_\theta^2 + k^2
\sigma_x^2)$ for $\lambda \in (0, 1]$ and $V(0) = \sigma_\theta^2 + \sigma_\varepsilon^2$, and
$\gamma(\lambda) = e^{ac} \sqrt{\sigma_\varepsilon^2 / V(\lambda)}$. An overall equilibrium is a
$\lambda^* \in [0, 1]$ with $\gamma(\lambda^*) = 1$ if $0 < \lambda^* < 1$, $\gamma(0) \ge 1$ if
$\lambda^* = 0$, and $\gamma(1) \le 1$ if $\lambda^* = 1$. Grossman and Stiglitz
(1980; not read; unverified) state that in this model a rational expectations equilibrium
exists for every fraction of informed traders, that without supply noise and with a cheap
enough signal there is no overall equilibrium, and that with supply noise there is exactly
one, at which the price does not reveal $\theta$. The statement to prove here:

0. the conditional variances are almost surely constant:
   $\operatorname{Var}(u \mid w_\lambda) = \sigma_\varepsilon^2 + \sigma_\theta^2 k^2
   \sigma_x^2 / (\sigma_\theta^2 + k^2 \sigma_x^2)$ with $k = a\sigma_\varepsilon^2/\lambda$ for
   $\lambda \in (0, 1]$, $\operatorname{Var}(u) = \sigma_\theta^2 + \sigma_\varepsilon^2$, and
   $\operatorname{Var}(u \mid \theta) = \sigma_\varepsilon^2$;
1. for every $\lambda \in [0, 1]$ there is a rational expectations equilibrium whose price is
   $\alpha + \beta w_\lambda$ with $\beta \ne 0$ when $\lambda > 0$ and a measurable function of
   $x$ alone when $\lambda = 0$, in which $\mathbb{E}[e^{-aW_U}] < \infty$ and
   $\mathbb{E}[e^{-aW_I}] = \gamma(\lambda)\, \mathbb{E}[e^{-aW_U}]$, so that
   $\mathbb{E} V(W_I) / \mathbb{E} V(W_U) = \gamma(\lambda)$;
2. if $\sigma_x^2 = 0$ and $c < \frac{1}{2a} \log(1 + \sigma_\theta^2 / \sigma_\varepsilon^2)$,
   there is no overall equilibrium;
3. if $\sigma_x^2 > 0$, then $\gamma$ is continuous and strictly increasing on $[0, 1]$, there is
   exactly one overall equilibrium $\lambda^*$, and if $\lambda^* > 0$ then for every $\alpha$
   and $\beta \ne 0$ the variable $\theta$ is not almost surely a measurable function of the
   price $\alpha + \beta w_{\lambda^*}$.

Sources: Sanford J. Grossman and Joseph E. Stiglitz, *On the Impossibility of Informationally
Efficient Markets*, The American Economic Review 70(3):393–408, 1980,
https://www.jstor.org/stable/1805228, Theorem 1 and Theorem 2 (part 1), Theorem 5(a) (part 2),
Theorem 3 and Corollary 1 (part 3) (not read; unverified); Sanford J. Grossman, *On the
Efficiency of Competitive Stock Markets Where Trades Have Diverse Information*, The Journal of
Finance 31(2):573–585, 1976, https://doi.org/10.1111/j.1540-6261.1976.tb01907.x, Section I, the
fully revealing price of the model without supply noise (not read; unverified); Markus K.
Brunnermeier, Asset Pricing under Asymmetric Information, Oxford University Press, 2001,
https://doi.org/10.1093/0198296983.001.0001, Section 3.1.1, *Competitive REE*, pp. 65–72, the
conditional variances of part 0 (not read; unverified). -/
public theorem_wanted grossman_stiglitz_impossibility {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ ε xs : Ω → ℝ) (θbar xbar a c W₀ : ℝ)
    (vθ vε vx : ℝ≥0) (hθ : Measurable θ) (hε : Measurable ε) (hx : Measurable xs)
    (hθlaw : P.map θ = gaussianReal θbar vθ) (hεlaw : P.map ε = gaussianReal 0 vε)
    (hxlaw : P.map xs = gaussianReal xbar vx) (hind₁ : IndepFun θ ε P)
    (hind₂ : IndepFun (fun ω => (θ ω, ε ω)) xs P) (hvθ : 0 < vθ) (hvε : 0 < vε) (ha : 0 < a)
    (hc : 0 < c) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) 1, condVariance P (fun ω => θ ω + ε ω)
        (MeasurableSpace.comap (fun ω => θ ω - a * vε / lam * (xs ω - xbar)) inferInstance)
        =ᵐ[P] fun _ => gsCondVar a vθ vε vx lam) ∧
    condVariance P (fun ω => θ ω + ε ω) ⊥ =ᵐ[P] (fun _ => gsCondVar a vθ vε vx 0) ∧
    condVariance P (fun ω => θ ω + ε ω) (MeasurableSpace.comap θ inferInstance)
      =ᵐ[P] (fun _ => (vε : ℝ)) ∧
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∃ (priceFn demI : ℝ × ℝ → ℝ) (demU : ℝ → ℝ),
      IsGSRationalExpectationsEquilibrium P θ ε xs θbar vε a c W₀ lam priceFn demI demU ∧
      (0 < lam → ∃ α β : ℝ, β ≠ 0 ∧ ∀ th x : ℝ,
        priceFn (th, x) = α + β * (th - a * vε / lam * (x - xbar))) ∧
      (lam = 0 → ∃ g : ℝ → ℝ, Measurable g ∧ ∀ th x : ℝ, priceFn (th, x) = g x) ∧
      gsUninformedLoss P θ ε xs a W₀ priceFn demU < ∞ ∧
      gsInformedLoss P θ ε xs a c W₀ priceFn demI =
        ENNReal.ofReal (gsGamma a c vθ vε vx lam) * gsUninformedLoss P θ ε xs a W₀ priceFn demU) ∧
    (vx = 0 → c < Real.log (1 + vθ / vε) / (2 * a) →
      ¬ ∃ lam, IsGSOverallEquilibrium (gsGamma a c vθ vε vx) lam) ∧
    (0 < vx → ContinuousOn (gsGamma a c vθ vε vx) (Set.Icc 0 1) ∧
      StrictMonoOn (gsGamma a c vθ vε vx) (Set.Icc 0 1) ∧
      (∃! lam, IsGSOverallEquilibrium (gsGamma a c vθ vε vx) lam) ∧
      ∀ lam, IsGSOverallEquilibrium (gsGamma a c vθ vε vx) lam → 0 < lam →
        ∀ (α β : ℝ), β ≠ 0 → ¬ ∃ g : ℝ → ℝ, Measurable g ∧
          θ =ᵐ[P] fun ω => g (α + β * (θ ω - a * vε / lam * (xs ω - xbar))))

-- An information economy with finite state space S, n agents and ℓ commodities.
private structure InformationEconomy (S : Type*) (n ℓ : ℕ) where
  -- the common prior
  prior : S → ℝ
  -- the cell of agent i's partition containing s
  cell : Fin n → S → Set S
  -- the state-contingent endowment
  endow : Fin n → S → Fin ℓ → ℝ
  -- the state-dependent utility of a bundle
  util : Fin n → (Fin ℓ → ℝ) → S → ℝ

-- Well-formedness of an information economy.
private def InformationEconomy.IsValid {S : Type*} [Fintype S] {n ℓ : ℕ}
    (E : InformationEconomy S n ℓ) : Prop :=
  (∀ s, 0 < E.prior s) ∧ ∑ s, E.prior s = 1 ∧ (∀ i s, s ∈ E.cell i s) ∧
    (∀ i s t, t ∈ E.cell i s → E.cell i t = E.cell i s) ∧
    (∀ i s, 0 ≤ E.endow i s) ∧
    (∀ i s t, t ∈ E.cell i s → E.endow i t = E.endow i s) ∧
    ∀ i s, ContinuousOn (fun z => E.util i z s) (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ici 0) fun z => E.util i z s

-- The cell of the meet containing s.
private def InformationEconomy.meetCell {S : Type*} {n ℓ : ℕ} (E : InformationEconomy S n ℓ)
    (s : S) : Set S :=
  ⋂₀ {A | s ∈ A ∧ ∀ i, ∀ t ∈ A, E.cell i t ⊆ A}

-- Ex ante expected utility.
private def InformationEconomy.exAnte {S : Type*} [Fintype S] {n ℓ : ℕ}
    (E : InformationEconomy S n ℓ) (i : Fin n) (x : S → Fin ℓ → ℝ) : ℝ :=
  ∑ s, E.prior s * E.util i (x s) s

-- Interim expected utility on the event C.
private def InformationEconomy.interim {S : Type*} [Fintype S] {n ℓ : ℕ}
    (E : InformationEconomy S n ℓ) (i : Fin n) (x : S → Fin ℓ → ℝ) (C : Set S) : ℝ :=
  (∑ s, C.indicator (fun s => E.prior s * E.util i (x s) s) s) / ∑ s, C.indicator E.prior s

-- A feasible allocation.
private def InformationEconomy.IsFeasible {S : Type*} {n ℓ : ℕ} (E : InformationEconomy S n ℓ)
    (y : Fin n → S → Fin ℓ → ℝ) : Prop :=
  (∀ i s, 0 ≤ y i s) ∧ ∀ s, ∑ i, y i s = ∑ i, E.endow i s

-- The endowment is ex ante Pareto optimal.
private def InformationEconomy.EndowIsParetoOptimal {S : Type*} [Fintype S] {n ℓ : ℕ}
    (E : InformationEconomy S n ℓ) : Prop :=
  ¬ ∃ y, E.IsFeasible y ∧ (∀ i, E.exAnte i (E.endow i) ≤ E.exAnte i (y i)) ∧
    ∃ i, E.exAnte i (E.endow i) < E.exAnte i (y i)

/-- **Milgrom–Stokey no-trade theorem.** Let $S$ be a finite set of states with a common prior
$\pi$, $\pi(s) > 0$ for every $s$ and $\sum_s \pi(s) = 1$. Each of $n$ agents has an information
partition $\mathcal{P}_i$ of $S$, with $\mathcal{P}_i(s)$ the cell containing $s$, a
state-contingent endowment $e_i \colon S \to \mathbb{R}^\ell_+$ constant on every cell of
$\mathcal{P}_i$, and a state-dependent utility $v_i(z, s)$ that is continuous and concave in
$z \in \mathbb{R}^\ell_+$. The meet cell $\mathcal{M}(s)$ is the smallest set containing $s$
that contains $\mathcal{P}_i(t)$ for every agent $i$ and each of its points $t$. For a
state-contingent bundle $x$ the ex ante utility is $U_i(x) = \sum_s \pi(s) v_i(x(s), s)$ and
the interim utility on an event $C$ is
$U_i(x \mid C) = \pi(C)^{-1} \sum_{s \in C} \pi(s) v_i(x(s), s)$. A feasible allocation is a
family $y_i \colon S \to \mathbb{R}^\ell_+$ with $\sum_i y_i(s) = \sum_i e_i(s)$ for every $s$;
the endowment is ex ante Pareto optimal if no feasible $y$ has $U_i(y_i) \ge U_i(e_i)$ for every
$i$ with strict inequality for some $i$. Suppose the endowment is ex ante Pareto optimal, let
$t$ be a trade ($e + t$ is a feasible allocation), and let $s_0$ be a state at which the event
that $t$ is acceptable to every agent, $U_i(e_i + t_i \mid \mathcal{P}_i(s)) \ge U_i(e_i \mid
\mathcal{P}_i(s))$, is common knowledge: it holds at every $s \in \mathcal{M}(s_0)$. Milgrom
and Stokey (1982, Section 2, Theorem 1; not read; unverified) state that, from an ex ante
Pareto optimal endowment, a trade whose acceptability to every agent is common knowledge
leaves every agent indifferent. The statement to prove here: every agent is indifferent,
$U_i(e_i + t_i \mid \mathcal{P}_i(s)) = U_i(e_i \mid \mathcal{P}_i(s))$
for every $i$ and every $s \in \mathcal{M}(s_0)$; and if every $v_i(\cdot, s)$ is strictly
concave on $\mathbb{R}^\ell_+$, then $t_i(s) = 0$ for every $i$ and every
$s \in \mathcal{M}(s_0)$.

Sources: Paul Milgrom and Nancy Stokey, *Information, trade and common knowledge*, Journal of
Economic Theory 26(1):17–27, 1982, https://doi.org/10.1016/0022-0531(82)90046-1, Section 2,
Theorem 1 (not read; unverified); Markus K. Brunnermeier, Asset Pricing under Asymmetric
Information, Oxford University Press, 2001, https://doi.org/10.1093/0198296983.001.0001,
Section 2.1, *No-Trade Theorems*, pp. 30–37 (not read; unverified). -/
public theorem_wanted milgrom_stokey_no_trade {S : Type*} [Fintype S] {n ℓ : ℕ}
    (E : InformationEconomy S n ℓ) (hE : E.IsValid) (hpo : E.EndowIsParetoOptimal)
    (t : Fin n → S → Fin ℓ → ℝ) (ht : E.IsFeasible fun i s => E.endow i s + t i s) (s₀ : S)
    (hck : ∀ s ∈ E.meetCell s₀, ∀ i, E.interim i (E.endow i) (E.cell i s) ≤
      E.interim i (fun s' => E.endow i s' + t i s') (E.cell i s)) :
    (∀ i, ∀ s ∈ E.meetCell s₀, E.interim i (fun s' => E.endow i s' + t i s') (E.cell i s) =
      E.interim i (E.endow i) (E.cell i s)) ∧
    ((∀ i s, StrictConcaveOn ℝ (Set.Ici 0) fun z => E.util i z s) →
      ∀ i, ∀ s ∈ E.meetCell s₀, t i s = 0)

end

end WantedExt.Economics.TatonnementInformationalEfficiencyWanted
