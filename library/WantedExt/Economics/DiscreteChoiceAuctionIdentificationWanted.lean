/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Conditional logit and nonparametric identification of auction models

McFadden's equivalence between the conditional logit model and the additive random utility
model with independent type I extreme value errors (with Yellott's converse), and the
Athey–Haile and Guerre–Perrigne–Vuong nonparametric identification results for standard
auctions.
-/

set_option autoImplicit false

namespace WantedExt.Economics.DiscreteChoiceAuctionIdentificationWanted

open MeasureTheory ProbabilityTheory Filter Matrix

noncomputable section

-- The type I extreme value (Gumbel) distribution function with location `η` and scale one,
-- `x ↦ exp (-exp (-(x - η)))`.
private def gumbelCDF (η x : ℝ) : ℝ :=
  Real.exp (-Real.exp (-(x - η)))

-- Probability that alternative `j` is chosen from the choice set `C` in the additive random
-- utility model with systematic utilities `V` and errors `ε`: the event that
-- `V j + ε j` is strictly larger than `V k + ε k` for every other `k ∈ C`.
private def choiceProbOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {J : ℕ}
    (ε : Fin J → Ω → ℝ) (V : Fin J → ℝ) (C : Finset (Fin J)) (j : Fin J) : ℝ :=
  (P {ω | ∀ k ∈ C, k ≠ j → V k + ε k ω < V j + ε j ω}).toReal

-- Conditional logit probability of `j` on the choice set `C`, `exp (V j) / ∑_{k ∈ C} exp (V k)`.
private def logitProbOn {J : ℕ} (V : Fin J → ℝ) (C : Finset (Fin J)) (j : Fin J) : ℝ :=
  Real.exp (V j) / ∑ k ∈ C, Real.exp (V k)

-- The inclusive value `log ∑_k exp (V k)`.
private def logSumExp {J : ℕ} (V : Fin J → ℝ) : ℝ :=
  Real.log (∑ k, Real.exp (V k))

-- The maximum utility `max_k (V k + ε k)`.
private def maxUtility {Ω : Type*} {J : ℕ} (ε : Fin J → Ω → ℝ) (V : Fin J → ℝ)
    (ω : Ω) : ℝ :=
  ⨆ k, V k + ε k ω

/-- **McFadden's conditional logit and extreme-value random utility equivalence theorem.** McFadden
(2001, equation (1) and subsection B; not read; unverified) states that the additive random utility
model with independent type I extreme value disturbances gives the conditional logit choice
probabilities, and describes the expected maximum utility and its gradient for such models; Yellott
(1977, the main characterization theorem; not read; unverified) states the converse for independent
identically distributed disturbances and choice sets of three or more alternatives.

The statement to prove here:
let $(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space, let $J \ge 1$ be the number of
alternatives, and let $\varepsilon_1, \dots, \varepsilon_J$ and $e_1, \dots, e_J$ be real
random variables on $\Omega$. For systematic utilities $V \in \mathbb{R}^J$, a choice set
$C \subseteq \{1, \dots, J\}$ and $j \in C$, let
$P_j(V; C) = \mathbb{P}(V_j + \varepsilon_j > V_k + \varepsilon_k$ for every
$k \in C$ with $k \ne j)$ be the probability that $j$ is chosen from $C$, and let
$P_j(V) = P_j(V; \{1, \dots, J\})$. Let $I(V) = \log \sum_{k=1}^{J} e^{V_k}$ be the inclusive
value and $U^{\star} = \max_{1 \le k \le J} (V_k + \varepsilon_k)$ the maximum utility. The
Gumbel distribution function of location $\eta \in \mathbb{R}$ and scale $1$ is
$x \mapsto \exp(-e^{-(x - \eta)})$, and
$\gamma = \lim_{n \to \infty} \bigl(\sum_{i=1}^{n} 1/i - \log n\bigr)$ is the
Euler–Mascheroni constant.

First, suppose that $\varepsilon_1, \dots, \varepsilon_J$ are measurable and mutually
independent and that each has the Gumbel law of location $0$,
$\mathbb{P}(\varepsilon_j \le x) = \exp(-e^{-x})$ for all $j$ and all $x \in \mathbb{R}$. Then:
(1) for every $V \in \mathbb{R}^J$, every choice set $C$ with at least two elements and every
$j \in C$, $P_j(V; C) = e^{V_j} / \sum_{k \in C} e^{V_k}$;
(2) for every $d \ge 0$, all attribute vectors $x_1, \dots, x_J \in \mathbb{R}^d$, every
parameter $\beta \in \mathbb{R}^d$ and every $j$, the utilities $V_l = x_l^\top \beta$ give the
conditional logit probabilities
$P_j(V) = e^{x_j^\top \beta} / \sum_{l=1}^{J} e^{x_l^\top \beta}$;
(3) for every $V$, every choice set $C$ with at least two elements and all $j, k \in C$,
$P_j(V; C) / P_k(V; C) = e^{V_j - V_k}$, so the odds of $j$ over $k$ depend neither on the
other alternatives in $C$ nor on their utilities (independence of irrelevant alternatives);
(4) for every $V$, the maximum utility $U^{\star}$ is integrable and
$\mathbb{P}(U^{\star} \le x) = \exp(-e^{-(x - I(V))})$ for every $x$, that is, $U^{\star}$ has
the Gumbel law of location $I(V)$;
(5) for every $V$, $\mathbb{E}[U^{\star}] = I(V) + \gamma$, stated as the convergence of
$\sum_{i=1}^{n} 1/i - \log n$ to $\mathbb{E}[U^{\star}] - I(V)$ as $n \to \infty$;
(6) for every $V$ and $j$, the function sending $c \in \mathbb{R}$ to the expected maximum
utility for the utilities obtained from $V$ by replacing $V_j$ with $c$ has derivative
$P_j(V)$ at $c = V_j$, that is, $\partial\, \mathbb{E}[U^{\star}] / \partial V_j = P_j(V)$;
(7) for every $V$, $j$ and $x$, the probability that $j$ is chosen and $U^{\star} \le x$
equals $P_j(V)\, \mathbb{P}(U^{\star} \le x)$, so the chosen alternative is independent of
the maximum utility.

Second (converse), suppose that $J \ge 3$, that $e_1, \dots, e_J$ are measurable, mutually
independent and identically distributed with no atoms, $\mathbb{P}(e_j = x) = 0$ for all $j$
and $x$, and that the choice probabilities of the model with errors $e_1, \dots, e_J$ are the
conditional logit probabilities $e^{V_j} / \sum_{k=1}^{J} e^{V_k}$ for every
$V \in \mathbb{R}^J$ and every $j$. Then there is $\eta \in \mathbb{R}$ such that every $e_j$
has the Gumbel law of location $\eta$, $\mathbb{P}(e_j \le x) = \exp(-e^{-(x - \eta)})$ for
all $j$ and $x$.

Sources: Daniel McFadden, *Economic Choices*, The American Economic Review 91(3):351–378,
2001, https://doi.org/10.1257/aer.91.3.351, the derivation of the multinomial logit model,
equation (1), from independent extreme value disturbances, and subsection B, *Models for
RUM-Consistent Choice Probabilities*, on the expected maximum utility of generalized extreme
value models and its gradient (not read; unverified).
John I. Yellott, Jr., *The relationship between Luce's Choice Axiom, Thurstone's Theory of
Comparative Judgment, and the double exponential distribution*, Journal of Mathematical
Psychology 15(2):109–144, 1977, https://doi.org/10.1016/0022-2496(77)90026-8, the main
characterization theorem for choice sets of three or more alternatives
(not read; unverified). -/
public theorem_wanted mcfadden_conditional_logit_random_utility {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {J : ℕ}
    (ε e : Fin J → Ω → ℝ) :
    0 < J →
    ((∀ j, Measurable (ε j)) → iIndepFun ε P →
      (∀ j x, (P {ω | ε j ω ≤ x}).toReal = gumbelCDF 0 x) →
      (∀ (V : Fin J → ℝ) (C : Finset (Fin J)), 2 ≤ C.card → ∀ j ∈ C,
        choiceProbOn P ε V C j = logitProbOn V C j) ∧
      (∀ (d : ℕ) (x : Fin J → Fin d → ℝ) (β : Fin d → ℝ) (j : Fin J),
        choiceProbOn P ε (fun l => x l ⬝ᵥ β) Finset.univ j =
          Real.exp (x j ⬝ᵥ β) / ∑ l, Real.exp (x l ⬝ᵥ β)) ∧
      (∀ (V : Fin J → ℝ) (C : Finset (Fin J)), 2 ≤ C.card → ∀ j ∈ C, ∀ k ∈ C,
        choiceProbOn P ε V C j / choiceProbOn P ε V C k = Real.exp (V j - V k)) ∧
      (∀ V : Fin J → ℝ, Integrable (maxUtility ε V) P) ∧
      (∀ (V : Fin J → ℝ) (x : ℝ),
        (P {ω | maxUtility ε V ω ≤ x}).toReal = gumbelCDF (logSumExp V) x) ∧
      (∀ V : Fin J → ℝ, Tendsto
        (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) - Real.log n) atTop
        (nhds (∫ ω, maxUtility ε V ω ∂P - logSumExp V))) ∧
      (∀ (V : Fin J → ℝ) (j : Fin J), HasDerivAt
        (fun c => ∫ ω, maxUtility ε (Function.update V j c) ω ∂P)
        (logitProbOn V Finset.univ j) (V j)) ∧
      ∀ (V : Fin J → ℝ) (j : Fin J) (x : ℝ),
        (P {ω | (∀ k, k ≠ j → V k + ε k ω < V j + ε j ω) ∧ maxUtility ε V ω ≤ x}).toReal =
          logitProbOn V Finset.univ j * (P {ω | maxUtility ε V ω ≤ x}).toReal) ∧
    (3 ≤ J → (∀ j, Measurable (e j)) → iIndepFun e P →
      (∀ j l, P.map (e j) = P.map (e l)) → (∀ j x, P {ω | e j ω = x} = 0) →
      (∀ (V : Fin J → ℝ) (j : Fin J),
        choiceProbOn P e V Finset.univ j = logitProbOn V Finset.univ j) →
      ∃ η : ℝ, ∀ j x, (P {ω | e j ω ≤ x}).toReal = gumbelCDF η x)

-- The order-statistic transform `∑_{i=k}^{n} C(n,i) F(v)^i (1 - F(v))^(n-i)`, the distribution
-- function of the `k`-th smallest of `n` independent draws with distribution function `F`.
private def orderStatCDF (n k : ℕ) (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1 - k),
    (n.choose (i + k) : ℝ) * F v ^ (i + k) * (1 - F v) ^ (n - (i + k))

-- `f` is a regular value density on `[vl, vh]`: `vl < vh`, and `f` is continuous and strictly
-- positive on `[vl, vh]` with integral one there.
private def IsRegularValueDensity (f : ℝ → ℝ) (vl vh : ℝ) : Prop :=
  vl < vh ∧ ContinuousOn f (Set.Icc vl vh) ∧ (∀ v ∈ Set.Icc vl vh, 0 < f v) ∧
    integral (volume.restrict (Set.Icc vl vh)) f = 1

-- The value distribution function `F(v) = ∫_{[vl, min v vh]} f`.
private def valueCDF (f : ℝ → ℝ) (vl vh v : ℝ) : ℝ :=
  integral (volume.restrict (Set.Icc vl (min v vh))) f

-- `β` is a strictly increasing symmetric Bayesian Nash equilibrium of the first-price auction
-- with `n` bidders and value density `f` on `[vl, vh]`, and `G` is its bid distribution
-- `G(b) = ∫_{v ∈ [vl, vh], β v ≤ b} f`: no deviation from `β v` to a bid `b` raises the
-- interim payoff `(v - b) G(b)^(n-1)`.
private def IsSymmetricFirstPriceEquilibrium (n : ℕ) (f : ℝ → ℝ) (vl vh : ℝ) (β G : ℝ → ℝ) :
    Prop :=
  StrictMonoOn β (Set.Icc vl vh) ∧
    (∀ b, G b = integral (volume.restrict (Set.Icc vl vh ∩ {v | β v ≤ b})) f) ∧
    ∀ v ∈ Set.Icc vl vh, ∀ b : ℝ, (v - b) * G b ^ (n - 1) ≤ (v - β v) * G (β v) ^ (n - 1)

-- `X` and `Y` have the same support: an open interval is null for `X` iff it is null for `Y`.
private def SameSupport {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ a b : ℝ, P {ω | X ω ∈ Set.Ioo a b} = 0 ↔ P {ω | Y ω ∈ Set.Ioo a b} = 0

-- The event that bidder `i` has the strictly highest value and every rival value, hence the
-- transaction price, is at most `v`.
private def WinsAtPriceAtMost {Ω : Type*} {n : ℕ} (V : Fin n → Ω → ℝ) (i : Fin n) (v : ℝ) :
    Set Ω :=
  {ω | (∀ j, j ≠ i → V j ω < V i ω) ∧ ∀ j, j ≠ i → V j ω ≤ v}

-- The `k`-th highest coordinate of `x`, `sup {v | at least k coordinates are ≥ v}`.
private def kthHighest {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  sSup {v : ℝ | k ≤ (Finset.univ.filter fun i => v ≤ x i).card}

-- The law `A ↦ ∫_A f` with Lebesgue density `f` on `ℝⁿ`.
private def densityLaw {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

-- `f` is an affiliated probability density on `ℝⁿ`: measurable, nonnegative, of total mass
-- one, and log-supermodular, `f x * f y ≤ f (x ⊔ y) * f (x ⊓ y)`.
private def IsAffiliatedDensity {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ densityLaw f Set.univ = 1 ∧
    ∀ x y, f x * f y ≤ f (x ⊔ y) * f (x ⊓ y)

-- A symmetric common-value payoff `u`, the value of the object given the signal profile:
-- invariant under permutations of the signals and strictly increasing.
private def IsCommonValuePayoff {n : ℕ} (u : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), u (x ∘ σ) = u x) ∧ StrictMono u

-- The symmetric ascending-auction transaction price, the dropout of the bidder with the
-- second-highest signal: `u` at the profile whose first two coordinates are the second-highest
-- signal and whose coordinate `i ≥ 3` (counting from one) is the `i`-th highest signal.
private def ascendingPrice {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  u fun i => if i.val ≤ 1 then kthHighest x 2 else kthHighest x (i.val + 1)

/-- **Athey–Haile nonparametric identification of auction models.** Athey and Haile (2002, Theorems
1, 2, 4 and 8; not read; unverified) state that in standard auctions with independent private values
the value distribution is identified from the law of any single order statistic, in particular of
the transaction price, and with asymmetric bidders from the winner's identity and the price, while
it is not identified from the transaction price for some affiliated and common-value models; Guerre,
Perrigne and Vuong (2000, equation (3) and Theorem 1; not read; unverified) state that in the
first-price auction each value is recovered from its equilibrium bid through the bid distribution
and density, so that the value distribution is identified from the bid distribution.

The statement to prove here: let
$(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space and let $n \ge 2$ be the number of
bidders. For a function $F : \mathbb{R} \to \mathbb{R}$ and $1 \le k \le n$, the
order-statistic transform is
$\Psi_{k,n}(F)(v) = \sum_{i=k}^{n} \binom{n}{i} F(v)^{i} (1 - F(v))^{n-i}$, and
$\varphi_n(s) = n s^{n-1} - (n-1) s^{n}$. A regular value density on
$[\underline{v}, \overline{v}]$ is a function $f$ such that $\underline{v} < \overline{v}$ and
$f$ is continuous and strictly positive on $[\underline{v}, \overline{v}]$ with
$\int_{\underline{v}}^{\overline{v}} f = 1$; its value distribution function is
$F_f(v) = \int_{[\underline{v}, \min(v, \overline{v})]} f$. A function $\beta$ is a strictly
increasing symmetric first-price equilibrium for $f$ with bid distribution $G$ when $\beta$ is
strictly increasing on $[\underline{v}, \overline{v}]$,
$G(b) = \int_{\{v \in [\underline{v}, \overline{v}] : \beta(v) \le b\}} f$ for every $b$, and
$(v - b)\, G(b)^{n-1} \le (v - \beta(v))\, G(\beta(v))^{n-1}$ for every
$v \in [\underline{v}, \overline{v}]$ and every bid $b \in \mathbb{R}$. For a random vector of
values $(V_1, \dots, V_n)$, bidder $i$ wins at a price at most $v$ when $V_j < V_i$ and
$V_j \le v$ for every $j \ne i$. Two real random variables have the same support when every
open interval has probability zero for one of them exactly when it has probability zero for the
other. A probability density $f$ on $\mathbb{R}^n$ is affiliated when it is measurable,
nonnegative, of total mass one and satisfies $f(x) f(y) \le f(x \vee y) f(x \wedge y)$ for the
coordinatewise maximum and minimum; $\mu_f$ denotes the law with density $f$. For
$x \in \mathbb{R}^n$, $x_{[k]} = \sup\{v : \text{at least } k \text{ coordinates of } x
\text{ are} \ge v\}$ is its $k$-th highest coordinate. A common-value payoff is a function
$u : \mathbb{R}^n \to \mathbb{R}$ that is invariant under permutations of its arguments and
strictly increasing in the coordinatewise order; its ascending-auction transaction price is
$u(x_{[2]}, x_{[2]}, x_{[3]}, \dots, x_{[n]})$.

Then:
(1) for independent measurable values $V_1, \dots, V_n$ with common distribution function $F$,
$\mathbb{P}(\text{at least } k \text{ of the } V_i \text{ are} \le v) = \Psi_{k,n}(F)(v)$ for
every $1 \le k \le n$ and every $v$, so the $k$-th smallest value $V_{(k:n)}$ has
distribution function $\Psi_{k,n}(F)$;
(2) for every $1 \le k \le n$, any two functions $F_1, F_2$ with values in $[0,1]$ and
$\Psi_{k,n}(F_1) = \Psi_{k,n}(F_2)$ are equal, so $F_V$ is identified from the law of any
single order statistic;
(3) $\Psi_{n-1,n}(F)(v) = \varphi_n(F(v))$ for every $F$ and $v$, so the transaction price
$V_{(n-1:n)}$ has distribution function $\varphi_n \circ F_V$;
(4) $\varphi_n$ is strictly increasing on $[0,1]$ and maps $[0,1]$ bijectively onto $[0,1]$;
(5) for every regular value density $f$ on $[\underline{v}, \overline{v}]$ and every strictly
increasing symmetric first-price equilibrium $\beta$ for $f$ with bid distribution $G$ that is
continuously differentiable on $(\underline{v}, \overline{v}]$, every
$v \in (\underline{v}, \overline{v})$ has a bid density $g > 0$ with $G'(\beta(v)) = g$,
$v = \beta(v) + G(\beta(v)) / ((n-1) g)$ and $F_f(v) = G(\beta(v))$;
(6) if $f_1, f_2$ are regular value densities on $[\underline{v}, \overline{v}]$ and
$\beta_1, \beta_2$ are strictly increasing symmetric first-price equilibria for $f_1$ and
$f_2$, both continuously differentiable on $(\underline{v}, \overline{v}]$, with the same bid
distribution $G$, then $F_{f_1} = F_{f_2}$ on $[\underline{v}, \overline{v}]$;
(7) for every number of bidders $n' \ge 2$ and all functions $F, F_1, F_2$ with values in
$[0,1]$, if $\Psi_{n-1,n}(F_1) = \Psi_{n-1,n}(F)$ and $\Psi_{n'-1,n'}(F_2) = \Psi_{n'-1,n'}(F)$
then $F_1 = F_2$, so the value distributions recovered from transaction prices with $n$ and
with $n'$ bidders coincide when they come from one $F$;
(8) for two random vectors of values $(V_1, \dots, V_n)$ and $(U_1, \dots, U_n)$, each with
measurable, mutually independent coordinates that have no atoms and pairwise the same support,
if $\mathbb{P}(\text{bidder } i \text{ wins at a price at most } v)$ is the same for both
vectors for every $i$ and $v$, then $\mathbb{P}(V_i \le x) = \mathbb{P}(U_i \le x)$ for every
$i$ and $x$;
(9) there are affiliated densities $f_1, f_2$ on $\mathbb{R}^n$ with $\mu_{f_1} \ne \mu_{f_2}$
such that the second-highest coordinate $x_{[2]}$ has the same law under $\mu_{f_1}$ and
$\mu_{f_2}$;
(10) there are an affiliated density $f$ on $\mathbb{R}^n$ that is invariant under
permutations of the coordinates and two common-value payoffs $u_1, u_2$ with
$\mu_f(u_1 \ne u_2) > 0$ whose ascending-auction transaction prices have the same law under
$\mu_f$.

Sources: Susan Athey and Philip A. Haile, *Identification of Standard Auction Models*,
Econometrica 70(6):2107–2140, 2002, https://doi.org/10.1111/1468-0262.00371, Section 3.1,
Theorem 1 with equation (4) in its proof (items 1 to 4 and 7), Theorem 2 (item 8), Theorem 4
(item 9) and Theorem 8 (item 10) (not read; unverified). Emmanuel Guerre, Isabelle Perrigne and
Quang Vuong, *Optimal Nonparametric Estimation of First-Price Auctions*, Econometrica
68(3):525–574, 2000, https://doi.org/10.1111/1468-0262.00123, Section 2.1, equation (3) and
Theorem 1 (items 5 and 6) (not read; unverified). -/
public theorem_wanted athey_haile_gpv_auction_identification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    2 ≤ n →
    (∀ (V : Fin n → Ω → ℝ) (F : ℝ → ℝ), (∀ i, Measurable (V i)) → iIndepFun V P →
      (∀ i x, (P {ω | V i ω ≤ x}).toReal = F x) → ∀ k v, 1 ≤ k → k ≤ n →
        (P {ω | k ≤ (Finset.univ.filter fun i => V i ω ≤ v).card}).toReal =
          orderStatCDF n k F v) ∧
    (∀ k, 1 ≤ k → k ≤ n → ∀ F1 F2 : ℝ → ℝ, (∀ v, F1 v ∈ Set.Icc (0 : ℝ) 1) →
      (∀ v, F2 v ∈ Set.Icc (0 : ℝ) 1) → orderStatCDF n k F1 = orderStatCDF n k F2 →
      F1 = F2) ∧
    (∀ (F : ℝ → ℝ) (v : ℝ), orderStatCDF n (n - 1) F v =
      n * F v ^ (n - 1) - ((n : ℝ) - 1) * F v ^ n) ∧
    StrictMonoOn (fun s : ℝ => n * s ^ (n - 1) - ((n : ℝ) - 1) * s ^ n) (Set.Icc 0 1) ∧
    Set.BijOn (fun s : ℝ => n * s ^ (n - 1) - ((n : ℝ) - 1) * s ^ n) (Set.Icc 0 1)
      (Set.Icc 0 1) ∧
    (∀ (f β G : ℝ → ℝ) (vl vh : ℝ), IsRegularValueDensity f vl vh →
      IsSymmetricFirstPriceEquilibrium n f vl vh β G → ContDiffOn ℝ 1 β (Set.Ioc vl vh) →
      ∀ v ∈ Set.Ioo vl vh, ∃ g : ℝ, 0 < g ∧ HasDerivAt G g (β v) ∧
        v = β v + G (β v) / (((n : ℝ) - 1) * g) ∧ valueCDF f vl vh v = G (β v)) ∧
    (∀ (f1 f2 β1 β2 G : ℝ → ℝ) (vl vh : ℝ), IsRegularValueDensity f1 vl vh →
      IsRegularValueDensity f2 vl vh → IsSymmetricFirstPriceEquilibrium n f1 vl vh β1 G →
      IsSymmetricFirstPriceEquilibrium n f2 vl vh β2 G →
      ContDiffOn ℝ 1 β1 (Set.Ioc vl vh) → ContDiffOn ℝ 1 β2 (Set.Ioc vl vh) →
      ∀ v ∈ Set.Icc vl vh, valueCDF f1 vl vh v = valueCDF f2 vl vh v) ∧
    (∀ n2, 2 ≤ n2 → ∀ F F1 F2 : ℝ → ℝ, (∀ v, F v ∈ Set.Icc (0 : ℝ) 1) →
      (∀ v, F1 v ∈ Set.Icc (0 : ℝ) 1) → (∀ v, F2 v ∈ Set.Icc (0 : ℝ) 1) →
      orderStatCDF n (n - 1) F1 = orderStatCDF n (n - 1) F →
      orderStatCDF n2 (n2 - 1) F2 = orderStatCDF n2 (n2 - 1) F → F1 = F2) ∧
    (∀ V U : Fin n → Ω → ℝ, (∀ i, Measurable (V i)) → (∀ i, Measurable (U i)) →
      iIndepFun V P → iIndepFun U P →
      (∀ i x, P {ω | V i ω = x} = 0) → (∀ i x, P {ω | U i ω = x} = 0) →
      (∀ i j, SameSupport P (V i) (V j)) → (∀ i j, SameSupport P (U i) (U j)) →
      (∀ i v, P (WinsAtPriceAtMost V i v) = P (WinsAtPriceAtMost U i v)) →
      ∀ i x, P {ω | V i ω ≤ x} = P {ω | U i ω ≤ x}) ∧
    (∃ f1 f2 : (Fin n → ℝ) → ℝ, IsAffiliatedDensity f1 ∧ IsAffiliatedDensity f2 ∧
      densityLaw f1 ≠ densityLaw f2 ∧
      ∀ v : ℝ, densityLaw f1 {x | kthHighest x 2 ≤ v} =
        densityLaw f2 {x | kthHighest x 2 ≤ v}) ∧
    ∃ (f u1 u2 : (Fin n → ℝ) → ℝ),
      IsAffiliatedDensity f ∧ (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x) ∧
      IsCommonValuePayoff u1 ∧ IsCommonValuePayoff u2 ∧
      0 < densityLaw f {x | u1 x ≠ u2 x} ∧
      ∀ v : ℝ, densityLaw f {x | ascendingPrice u1 x ≤ v} =
        densityLaw f {x | ascendingPrice u2 x ≤ v}

end

end WantedExt.Economics.DiscreteChoiceAuctionIdentificationWanted
