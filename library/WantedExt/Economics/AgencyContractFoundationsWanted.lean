/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-! # Agency and contract foundations

Principal–agent moral hazard, the first-order approach, moral hazard in teams and the
Hart–Moore property-rights model of the firm.
-/

set_option autoImplicit false

namespace WantedExt.Economics.AgencyContractFoundationsWanted

/-! ## The principal–agent moral hazard model -/

-- Principal–agent moral hazard model. Actions form an interval A ⊆ ℝ with cost c; the
-- contractible pair z = (x, y) has density f a z with respect to a fixed reference measure,
-- with support independent of a ∈ A; the agent has a strictly increasing, strictly concave
-- utility u over money and reservation utility Ubar; the risk-neutral principal receives the
-- real outcome x minus the wage w. The reference measure on outcome-signal pairs is sigma-finite.
private structure MoralHazardModel (Y : Type*) [MeasurableSpace Y] where
  -- The reference measure on outcome–signal pairs.
  refMeasure : MeasureTheory.Measure (ℝ × Y)
  refMeasure_sigmaFinite : MeasureTheory.SigmaFinite refMeasure
  -- The interval of actions.
  A : Set ℝ
  convex_A : Convex ℝ A
  -- The cost of effort.
  c : ℝ → ℝ
  -- The density f a (x, y).
  f : ℝ → ℝ × Y → ℝ
  f_nonneg : ∀ a z, 0 ≤ f a z
  integral_f : ∀ a ∈ A, MeasureTheory.integral refMeasure (f a) = 1
  support_eq : ∀ a ∈ A, ∀ a' ∈ A, ∀ z, 0 < f a z ↔ 0 < f a' z
  -- The agent's utility over money.
  u : ℝ → ℝ
  u_strictMono : StrictMono u
  u_strictConcave : StrictConcaveOn ℝ Set.univ u
  -- The reservation utility.
  Ubar : ℝ

variable {Y : Type*} [MeasurableSpace Y]

-- Agent's expected utility. U(s, a) = ∫ u (s z) * f a z - c a.
private noncomputable def agentUtility (M : MoralHazardModel Y) (s : ℝ × Y → ℝ) (a : ℝ) : ℝ :=
  MeasureTheory.integral M.refMeasure (fun z => M.u (s z) * M.f a z) - M.c a

-- Principal's expected payoff. ∫ (x - s z) * f a z.
private noncomputable def principalPayoff (M : MoralHazardModel Y) (s : ℝ × Y → ℝ) (a : ℝ) : ℝ :=
  MeasureTheory.integral M.refMeasure (fun z => (z.1 - s z) * M.f a z)

-- Contracts with a wage floor. Wage schedules s with floor ≤ s z everywhere (no floor when
-- floor = ⊥) that are measurable and whose expected wage, utility and principal payoff are
-- integrable at every action.
private def contracts (M : MoralHazardModel Y) (floor : WithBot ℝ) : Set (ℝ × Y → ℝ) :=
  {s | MeasureTheory.StronglyMeasurable s ∧ (∀ z, floor ≤ ((s z : ℝ) : WithBot ℝ)) ∧
    ∀ a ∈ M.A, MeasureTheory.Integrable (fun z => M.u (s z) * M.f a z) M.refMeasure ∧
      MeasureTheory.Integrable (fun z => s z * M.f a z) M.refMeasure ∧
      MeasureTheory.Integrable (fun z => (z.1 - s z) * M.f a z) M.refMeasure}

-- Outcome-only contracts. The contracts of contracts M floor that depend on x alone.
private def outcomeContracts (M : MoralHazardModel Y) (floor : WithBot ℝ) : Set (ℝ × Y → ℝ) :=
  {s | s ∈ contracts M floor ∧ ∃ g : ℝ → ℝ, ∀ z, s z = g z.1}

-- Incentive compatibility. a ∈ argmax_{a' ∈ A} U(s, a').
private def IsIncentiveCompatible (M : MoralHazardModel Y) (s : ℝ × Y → ℝ) (a : ℝ) : Prop :=
  a ∈ M.A ∧ ∀ a' ∈ M.A, agentUtility M s a' ≤ agentUtility M s a

-- Individual rationality. Ubar ≤ U(s, a).
private def IsIndividuallyRational (M : MoralHazardModel Y) (s : ℝ × Y → ℝ) (a : ℝ) : Prop :=
  M.Ubar ≤ agentUtility M s a

-- Optimal contract. (s, a) solves the principal's problem over the class C: it is incentive
-- compatible and individually rational, and no such pair from C pays the principal more.
private def IsOptimal (M : MoralHazardModel Y) (C : Set (ℝ × Y → ℝ)) (s : ℝ × Y → ℝ) (a : ℝ) :
    Prop :=
  s ∈ C ∧ IsIncentiveCompatible M s a ∧ IsIndividuallyRational M s a ∧
    ∀ s' ∈ C, ∀ a', IsIncentiveCompatible M s' a' → IsIndividuallyRational M s' a' →
      principalPayoff M s' a' ≤ principalPayoff M s a

-- Relaxed problem. Incentive compatibility is replaced by a ∈ A and the first-order condition
-- ∂ₐ U(s, a) = 0.
private def IsRelaxedOptimal (M : MoralHazardModel Y) (C : Set (ℝ × Y → ℝ)) (s : ℝ × Y → ℝ)
    (a : ℝ) : Prop :=
  s ∈ C ∧ a ∈ M.A ∧ HasDerivAt (agentUtility M s) 0 a ∧ IsIndividuallyRational M s a ∧
    ∀ s' ∈ C, ∀ a' ∈ M.A, HasDerivAt (agentUtility M s') 0 a' →
      IsIndividuallyRational M s' a' → principalPayoff M s' a' ≤ principalPayoff M s a

-- Validity of the first-order approach over C: every solution of the relaxed problem solves the
-- original problem.
private def FirstOrderApproachValid (M : MoralHazardModel Y) (C : Set (ℝ × Y → ℝ)) : Prop :=
  ∀ s a, IsRelaxedOptimal M C s a → IsOptimal M C s a

-- Sufficient statistic. f a (x, y) = g x a * h (x, y) for all (x, y) and a ∈ A, with g, h ≥ 0, h
-- measurable and x ↦ g x a measurable for every a.
private def IsSufficientStatistic (M : MoralHazardModel Y) : Prop :=
  ∃ g : ℝ → ℝ → ℝ, ∃ h : ℝ × Y → ℝ, (∀ a, Measurable fun x => g x a) ∧ Measurable h ∧
    (∀ x a, 0 ≤ g x a) ∧ (∀ z, 0 ≤ h z) ∧ ∀ z, ∀ a ∈ M.A, M.f a z = g z.1 a * h z

-- Informative signal. x is not a sufficient statistic for (x, y) with respect to a.
private def IsInformative (M : MoralHazardModel Y) : Prop :=
  ¬ IsSufficientStatistic M

-- Likelihood ratio f_a (z | a) / f (z | a).
private noncomputable def likelihoodRatio (M : MoralHazardModel Y) (a : ℝ) (z : ℝ × Y) : ℝ :=
  deriv (fun b => M.f b z) a / M.f a z

-- Informative at a. The likelihood ratio at a is not almost everywhere a function of x alone
-- under the law f a · refMeasure of (x, y) at a.
private def IsInformativeAt (M : MoralHazardModel Y) (a : ℝ) : Prop :=
  ¬ ∃ φ : ℝ → ℝ, ∀ᶠ z in MeasureTheory.ae M.refMeasure,
    0 < M.f a z → likelihoodRatio M a z = φ z.1

-- Differentiation under the integral at interior actions. Let f_a be the derivative of f in a. At
-- every interior action a, the function f_a (· | a) is integrable with integral 0 and, for every
-- contract s, the function u(s) f_a (· | a) is integrable and
-- ∂ₐ U(s, a) = ∫ u(s) f_a (· | a) - c' a.
private def DifferentiatesUnderIntegral (M : MoralHazardModel Y) (floor : WithBot ℝ) : Prop :=
  ∀ a ∈ interior M.A,
    MeasureTheory.Integrable (fun z => deriv (fun b => M.f b z) a) M.refMeasure ∧
    MeasureTheory.integral M.refMeasure (fun z => deriv (fun b => M.f b z) a) = 0 ∧
    ∀ s ∈ contracts M floor,
      MeasureTheory.Integrable (fun z => M.u (s z) * deriv (fun b => M.f b z) a) M.refMeasure ∧
      HasDerivAt (agentUtility M s) (MeasureTheory.integral M.refMeasure
        (fun z => M.u (s z) * deriv (fun b => M.f b z) a) - deriv M.c a) a

-- Pareto improvement. The agent's best response a' to s' makes both parties weakly better off
-- than (s, a) and one of them strictly better off.
private def IsParetoImprovement (M : MoralHazardModel Y) (s' : ℝ × Y → ℝ) (a' : ℝ)
    (s : ℝ × Y → ℝ) (a : ℝ) : Prop :=
  IsIncentiveCompatible M s' a' ∧ agentUtility M s a ≤ agentUtility M s' a' ∧
    principalPayoff M s a ≤ principalPayoff M s' a' ∧
    (agentUtility M s a < agentUtility M s' a' ∨ principalPayoff M s a < principalPayoff M s' a')

/-- **Holmström's sufficient statistic principle.**

A principal–agent moral hazard problem with a signal valued in a measurable space $Y$ consists
of a convex set $A\subseteq\mathbb{R}$ of actions, a cost of effort
$c\colon\mathbb{R}\to\mathbb{R}$, a $\sigma$-finite measure $\nu$ on $\mathbb{R}\times Y$, and
densities $f(x,y\mid a)\ge 0$ with $\int f(\cdot\mid a)\,d\nu=1$ for $a\in A$ whose positivity
set does not depend on $a\in A$;
the agent has a strictly increasing, strictly concave utility $u$ over money and a reservation
utility $\bar U$, and the risk-neutral principal receives the outcome $x$ minus the wage. Fix a
lower bound $\underline s\in\mathbb{R}\cup\lbrace-\infty\rbrace$ on wages. A contract is a
strongly measurable wage schedule $s(x,y)\ge\underline s$ such that, for every $a\in A$, the
functions $u(s)f(\cdot\mid a)$, $s\,f(\cdot\mid a)$ and $(x-s)f(\cdot\mid a)$ are
$\nu$-integrable; an outcome contract is a contract that depends on $x$ alone. Write
$U(s,a)=\int u(s(x,y))f(x,y\mid a)\,d\nu-c(a)$ for the agent's expected utility and
$\int(x-s(x,y))f(x,y\mid a)\,d\nu$ for the principal's expected payoff. A pair $(s,a)$ is
incentive compatible if $a\in A$ and $U(s,a')\le U(s,a)$ for every $a'\in A$, and individually
rational if $U(s,a)\ge\bar U$. It is optimal in a class $\mathcal{K}$ of contracts if
$s\in\mathcal{K}$, $(s,a)$ is incentive compatible and individually rational, and no such pair
with contract in $\mathcal{K}$ gives the principal a higher payoff; it solves the relaxed problem
in $\mathcal{K}$ if the same holds with incentive compatibility replaced, for $(s,a)$ and for
every competing pair, by $a\in A$ and $\partial_aU(s,a)=0$. The first-order approach is valid in
$\mathcal{K}$ if every solution of the relaxed problem in $\mathcal{K}$ is optimal in
$\mathcal{K}$. The outcome $x$ is a sufficient statistic for $(x,y)$ with respect to $a$ if there
are nonnegative functions $g,h$, with $h$ and every $g(\cdot,a)$ measurable, such that
$f(x,y\mid a)=g(x,a)h(x,y)$ for all $(x,y)$ and all $a\in A$, and $y$ is informative about $a$
if $x$ is not a sufficient statistic. With $f_a$ the derivative of $f$ in
$a$, the signal $y$ is informative about $a$ at $a^*$ if no function $\phi$ of $x$ satisfies
$f_a(x,y\mid a^*)/f(x,y\mid a^*)=\phi(x)$ for $\nu$-almost every $(x,y)$ with
$f(x,y\mid a^*)>0$. A pair $(s',a')$ is a Pareto improvement on $(s,a)$ if $(s',a')$ is
incentive compatible, $U(s',a')\ge U(s,a)$, the principal's payoff at $(s',a')$ is at least that
at $(s,a)$, and one of these two inequalities is strict.

Holmström (1979, Section 4, condition (13) and Proposition 1, and Section 5, conditions (16) and
(17) and Proposition 3; not read; unverified) states that, when the first-order approach is valid,
an optimal contract satisfies a first-order condition of the form in item 1, and that a second
signal $y$ yields a Pareto improvement exactly when it is informative about the action.

The statement to prove here: assume that $a\mapsto f(x,y\mid a)$ is differentiable for every
$(x,y)$, and that $u$ and $c$ are differentiable with $c'(a)>0$ for every $a\in A$. Assume that
utility may be differentiated under the integral at every interior action $a$ of $A$: the function
$f_a(\cdot\mid a)$ is $\nu$-integrable with integral $0$ and, for every contract $s$, the function
$u(s)f_a(\cdot\mid a)$ is $\nu$-integrable and
$\partial_aU(s,a)=\int u(s)f_a(\cdot\mid a)\,d\nu-c'(a)$. Assume that the first-order approach is
valid both in the outcome contracts and in the contracts, and that the relaxed problem in the
contracts has a solution; without a solution the first-order approach is vacuously valid there, and
item 1 can fail. Then:

1. (Characterization.) If $(s,a^*)$ is optimal in the contracts and $a^*$ lies in the interior of
   $A$, there are $\lambda\ge 0$ and $\mu>0$ such that for $\nu$-almost every $(x,y)$ with
   $s(x,y)>\underline s$ and $f(x,y\mid a^*)>0$
   $$\frac{1}{u'(s(x,y))}=\lambda+\mu\,\frac{f_a(x,y\mid a^*)}{f(x,y\mid a^*)}.$$
2. (Informativeness.) Suppose $\underline s=-\infty$, and let $(s,a^*)$ be optimal in the outcome
   contracts with $a^*$ in the interior of $A$. If $y$ is informative about $a$ at $a^*$, then
   some contract $s'$ and action $a'$ give a Pareto improvement $(s',a')$ on $(s,a^*)$.
   Conversely, if some contract $s'$ and action $a'$ give a Pareto improvement on $(s,a^*)$, then
   $y$ is informative about $a$.

Source: Bengt Holmström, *Moral Hazard and Observability*, *The Bell Journal of Economics*
10(1):74–91, 1979, https://doi.org/10.2307/3003320, Section 4, condition (13) and Proposition 1,
and Section 5, conditions (16) and (17) and Proposition 3 (not read; unverified).
-/
public theorem_wanted holmstrom_sufficient_statistic (M : MoralHazardModel Y)
    (floor : WithBot ℝ) :
    (∀ z, Differentiable ℝ (fun a => M.f a z)) → Differentiable ℝ M.u →
    Differentiable ℝ M.c → (∀ a ∈ M.A, 0 < deriv M.c a) →
    DifferentiatesUnderIntegral M floor →
    FirstOrderApproachValid M (outcomeContracts M floor) →
    FirstOrderApproachValid M (contracts M floor) →
    (∃ t b, IsRelaxedOptimal M (contracts M floor) t b) →
    (∀ s a, a ∈ interior M.A → IsOptimal M (contracts M floor) s a →
      ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 < mu ∧ ∀ᶠ z in MeasureTheory.ae M.refMeasure,
        floor < ((s z : ℝ) : WithBot ℝ) → 0 < M.f a z →
          1 / deriv M.u (s z) = lam + mu * likelihoodRatio M a z) ∧
    (floor = ⊥ → ∀ s a, a ∈ interior M.A → IsOptimal M (outcomeContracts M floor) s a →
      (IsInformativeAt M a →
        ∃ s' ∈ contracts M floor, ∃ a', IsParetoImprovement M s' a' s a) ∧
      ((∃ s' ∈ contracts M floor, ∃ a', IsParetoImprovement M s' a' s a) → IsInformative M))

/-! ## Finitely many outcomes: the first-order approach -/

-- Finite-outcome agency model. Outcomes x₁ < ⋯ < xₘ with probabilities p j a > 0 on the action
-- interval A, twice differentiable in a and summing to 1; agent utility Σ p j a * u (s j) - a
-- with u strictly increasing and strictly concave; risk-neutral principal.
private structure FiniteAgencyModel (m : ℕ) where
  -- The outcomes.
  x : Fin m → ℝ
  x_strictMono : StrictMono x
  -- The action interval.
  A : Set ℝ
  convex_A : Convex ℝ A
  -- The outcome probabilities.
  p : Fin m → ℝ → ℝ
  p_pos : ∀ j, ∀ a ∈ A, 0 < p j a
  sum_p : ∀ a ∈ A, ∑ j, p j a = 1
  p_contDiff : ∀ j, ContDiff ℝ 2 (p j)
  -- The agent's utility over wages.
  u : ℝ → ℝ
  u_strictMono : StrictMono u
  u_strictConcave : StrictConcaveOn ℝ Set.univ u
  -- The reservation utility.
  Ubar : ℝ

namespace FiniteAgencyModel

variable {m : ℕ}

-- Agent's utility U(s, a) = Σ p j a * u (s j) - a.
private noncomputable def utility (M : FiniteAgencyModel m) (s : Fin m → ℝ) (a : ℝ) : ℝ :=
  ∑ j, M.p j a * M.u (s j) - a

-- Principal's payoff Σ p j a * (x j - s j).
private noncomputable def payoff (M : FiniteAgencyModel m) (s : Fin m → ℝ) (a : ℝ) : ℝ :=
  ∑ j, M.p j a * (M.x j - s j)

-- Distribution function F j a = p 1 a + ⋯ + p j a.
private noncomputable def cdf (M : FiniteAgencyModel m) (j : Fin m) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => i ≤ j), M.p i a

-- MLRP. p j' a / p j a is nondecreasing in j for every a ∈ A.
private def SatisfiesMLRP (M : FiniteAgencyModel m) : Prop :=
  ∀ a ∈ M.A, Monotone (fun j => deriv (M.p j) a / M.p j a)

-- CDFC. Each F j is convex on A.
private def SatisfiesCDFC (M : FiniteAgencyModel m) : Prop :=
  ∀ j, ConvexOn ℝ M.A (M.cdf j)

-- Optimal contract. (s, a) is incentive compatible, individually rational and maximizes the
-- principal's payoff among such pairs.
private def IsOptimal (M : FiniteAgencyModel m) (s : Fin m → ℝ) (a : ℝ) : Prop :=
  a ∈ M.A ∧ (∀ b ∈ M.A, M.utility s b ≤ M.utility s a) ∧ M.Ubar ≤ M.utility s a ∧
    ∀ s' a', a' ∈ M.A → (∀ b ∈ M.A, M.utility s' b ≤ M.utility s' a') →
      M.Ubar ≤ M.utility s' a' → M.payoff s' a' ≤ M.payoff s a

-- Agent's first-order (KKT) condition on A: a ∈ A and U(s, ·) has a derivative d at a with
-- d (b - a) ≤ 0 for all b ∈ A. If A has more than one point, this says d = 0 at interior actions,
-- d ≤ 0 at the left endpoint and d ≥ 0 at the right endpoint; if A is a single point, it says
-- nothing about d.
private def SatisfiesFOC (M : FiniteAgencyModel m) (s : Fin m → ℝ) (a : ℝ) : Prop :=
  a ∈ M.A ∧ ∃ d, HasDerivAt (M.utility s) d a ∧ ∀ b ∈ M.A, d * (b - a) ≤ 0

-- Relaxed optimum. Incentive compatibility is replaced by the agent's first-order condition on
-- A.
private def IsRelaxedOptimal (M : FiniteAgencyModel m) (s : Fin m → ℝ) (a : ℝ) : Prop :=
  M.SatisfiesFOC s a ∧ M.Ubar ≤ M.utility s a ∧
    ∀ s' a', M.SatisfiesFOC s' a' → M.Ubar ≤ M.utility s' a' →
      M.payoff s' a' ≤ M.payoff s a

end FiniteAgencyModel

/-- **Mirrlees–Rogerson first-order approach theorem.**

Consider outcomes $x_1<\dots<x_m$, a convex set $A\subseteq\mathbb{R}$ of actions, and outcome
probabilities $p_j(a)$, each twice continuously differentiable in $a\in\mathbb{R}$, with
$p_j(a)>0$ and $\sum_jp_j(a)=1$ for $a\in A$. The agent's utility $u$ over wages is strictly
increasing and strictly concave and her reservation utility is $\bar U$; a wage schedule
$s=(s_1,\dots,s_m)$ and an action $a$ give her $U(s,a)=\sum_jp_j(a)u(s_j)-a$ and give the
risk-neutral principal $\sum_jp_j(a)(x_j-s_j)$. Put $F_j(a)=p_1(a)+\dots+p_j(a)$. The family
satisfies the monotone likelihood ratio property if $p_j'(a)/p_j(a)$ is nondecreasing in $j$ for
every $a\in A$, and the convexity of the distribution function condition if every $F_j$ is
convex on $A$. A pair $(s,a)$ is optimal if $a\in A$, $U(s,b)\le U(s,a)$ for every $b\in A$,
$U(s,a)\ge\bar U$, and every pair $(s',a')$ with these three properties gives the principal at
most the payoff of $(s,a)$. A pair $(s,a)$ satisfies the agent's first-order condition on $A$ if
$a\in A$ and $U(s,\cdot)$ has a derivative $d$ at $a$ with $d\,(b-a)\le 0$ for every $b\in A$.
If $A$ has more than one point, this means $d=0$ at an interior action, $d\le 0$ at a left
endpoint and $d\ge 0$ at a right endpoint of $A$; if $A$ is a single point, it leaves $d$ free.
A pair solves the relaxed problem if it satisfies the first-order condition on $A$ and
$U(s,a)\ge\bar U$, and every pair with these two properties gives the principal at most its
payoff.

Rogerson (1985, Section 4 and Section 5, Proposition 1 and Corollaries 1 and 3; not read;
unverified) states that under the monotone likelihood ratio property and the convexity of the
distribution function condition the first-order approach is valid and the optimal wage schedule is
nondecreasing; Mirrlees (1999, Section 4; not read; unverified) gives examples in which the
first-order approach is invalid.

The statement to prove here: if the family satisfies the monotone likelihood ratio property and the
convexity of the distribution function condition, then every solution $(s,a)$ of the relaxed problem
is optimal, and its wage schedule is nondecreasing: $s_j\le s_k$ whenever $j\le k$.

The cited sources state the relaxed problem with the condition $\partial_aU(s,a)=0$ and do not
state its form at endpoints of $A$; it is part of the statement to prove.

Sources: William P. Rogerson, *The First-Order Approach to Principal-Agent Problems*,
*Econometrica* 53(6):1357–1367, 1985, https://doi.org/10.2307/1913212, Section 4 (the
conditions) and Section 5, Proposition 1 and Corollaries 1 and 3 (not read; unverified). J. A.
Mirrlees, *The Theory of Moral Hazard and Unobservable Behaviour: Part I*, *The Review of
Economic Studies* 66(1):3–21, 1999, https://doi.org/10.1111/1467-937x.00075, Section 4 (examples
in which the first-order approach is invalid) (not read; unverified).
-/
public theorem_wanted mirrlees_rogerson_first_order_approach (m : ℕ)
    (M : FiniteAgencyModel m) :
    M.SatisfiesMLRP → M.SatisfiesCDFC →
      ∀ s a, M.IsRelaxedOptimal s a → M.IsOptimal s a ∧ Monotone s

/-! ## Moral hazard in teams -/

-- Team model. Agents i : Fin n choose efforts aᵢ ≥ 0 at cost vᵢ (strictly increasing, convex,
-- differentiable, vᵢ 0 = 0); output is strictly increasing, concave and differentiable on the
-- nonnegative orthant with output 0 at 0.
private structure TeamModel (n : ℕ) where
  -- The effort costs.
  v : Fin n → ℝ → ℝ
  v_strictMono : ∀ i, StrictMonoOn (v i) (Set.Ici 0)
  v_convex : ∀ i, ConvexOn ℝ (Set.Ici 0) (v i)
  v_diff : ∀ i, Differentiable ℝ (v i)
  v_zero : ∀ i, v i 0 = 0
  -- The output function.
  output : (Fin n → ℝ) → ℝ
  output_strictMono : StrictMonoOn output (Set.Ici 0)
  output_concave : ConcaveOn ℝ (Set.Ici 0) output
  output_diff : Differentiable ℝ output
  output_zero : output 0 = 0

namespace TeamModel

variable {n : ℕ}

-- Net surplus x(a) - Σ vᵢ(aᵢ).
private noncomputable def surplus (T : TeamModel n) (a : Fin n → ℝ) : ℝ :=
  T.output a - ∑ i, T.v i (a i)

-- Efficient effort profile: maximizes net surplus over a ≥ 0.
private def IsEfficient (T : TeamModel n) (a : Fin n → ℝ) : Prop :=
  0 ≤ a ∧ ∀ b, 0 ≤ b → T.surplus b ≤ T.surplus a

-- Nash equilibrium of the effort game under sharing rules s: no agent gains from any effort t ≥
-- 0, agent i receiving sᵢ(x(a)) - vᵢ(aᵢ).
private def IsNash (T : TeamModel n) (s : Fin n → ℝ → ℝ) (a : Fin n → ℝ) : Prop :=
  0 ≤ a ∧ ∀ i, ∀ t : ℝ, 0 ≤ t →
    s i (T.output (Function.update a i t)) - T.v i t ≤ s i (T.output a) - T.v i (a i)

-- Budget-breaking sharing rule sᵢ(y) = bᵢ if y ≥ x(a*) and 0 otherwise.
private noncomputable def budgetBreakingRule (T : TeamModel n) (astar b : Fin n → ℝ) :
    Fin n → ℝ → ℝ :=
  fun i y => if T.output astar ≤ y then b i else 0

end TeamModel

-- Budget balance Σ sᵢ(y) = y for every y.
private def IsBudgetBalanced {n : ℕ} (s : Fin n → ℝ → ℝ) : Prop :=
  ∀ y, ∑ i, s i y = y

/-- **Holmström's moral hazard in teams theorem.**

A team of $n$ agents chooses efforts $a=(a_1,\dots,a_n)$ with $a_i\ge 0$. Agent $i$'s cost $v_i$
is strictly increasing and convex on $[0,\infty)$, differentiable, and satisfies $v_i(0)=0$. The
output $x\colon\mathbb{R}^n\to\mathbb{R}$ is differentiable, concave on the nonnegative orthant,
strictly increasing there ($x(a)<x(a')$ whenever $0\le a\le a'$ componentwise and $a\ne a'$), and
satisfies $x(0)=0$. An effort profile $a^*\ge 0$ is efficient if it maximizes
$x(a)-\sum_iv_i(a_i)$ over all $a\ge 0$. A sharing rule is a profile $s=(s_1,\dots,s_n)$ of real
functions of output; it is budget balanced if $\sum_is_i(y)=y$ for every real $y$, and $a\ge 0$
is a Nash equilibrium under it if, for every agent $i$ and every $t\ge 0$,
$s_i(x(a'))-v_i(t)\le s_i(x(a))-v_i(a_i)$, where $a'$ is $a$ with $a_i$ replaced by $t$.

Holmström (1982, Section 2, Theorem 1 and Theorem 2 with the sharing rules (8); not read;
unverified) states, for at least two agents and an efficient effort profile whose efforts are all
positive, that no budget-balanced sharing rule makes it a Nash equilibrium, and that sharing rules
which break the budget can.

The statement to prove here: let $n\ge 2$ and let $a^*$ be efficient with $a^*_i>0$ for every $i$.
Then:

1. (Impossibility.) No budget-balanced sharing rule whose functions $s_i$ are all differentiable
   makes $a^*$ a Nash equilibrium.
2. (Existence of shares.) There are numbers $b_1,\dots,b_n$ with $b_i\ge v_i(a^*_i)$ for every
   $i$ and $b_1+\dots+b_n=x(a^*)$.
3. (Budget breaking.) For any such numbers, the sharing rule $s_i(y)=b_i$ if $y\ge x(a^*)$ and
   $s_i(y)=0$ otherwise satisfies $\sum_is_i(y)\le y$ for every $y\ge 0$, and $a^*$ is a Nash
   equilibrium under it.

Source: Bengt Holmström, *Moral Hazard in Teams*, *The Bell Journal of Economics*
13(2):324–340, 1982, https://doi.org/10.2307/3003457, Section 2, Theorem 1 (impossibility under
budget balance) and Theorem 2 with the sharing rules (8) (budget breaking)
(not read; unverified).
-/
public theorem_wanted holmstrom_moral_hazard_in_teams (n : ℕ) (T : TeamModel n)
    (astar : Fin n → ℝ) :
    2 ≤ n → T.IsEfficient astar → (∀ i, 0 < astar i) →
    (¬ ∃ s : Fin n → ℝ → ℝ, IsBudgetBalanced s ∧ (∀ i, Differentiable ℝ (s i)) ∧
      T.IsNash s astar) ∧
    (∃ b : Fin n → ℝ, (∀ i, T.v i (astar i) ≤ b i) ∧ ∑ i, b i = T.output astar) ∧
    ∀ b : Fin n → ℝ, (∀ i, T.v i (astar i) ≤ b i) → ∑ i, b i = T.output astar →
      (∀ y : ℝ, 0 ≤ y → ∑ i, T.budgetBreakingRule astar b i y ≤ y) ∧
      T.IsNash (T.budgetBreakingRule astar b) astar

/-! ## The Hart–Moore property-rights model -/

-- Hart–Moore coalitional model. Agents I invest xᵢ ∈ [0, x̄ᵢ] at cost Cᵢ (twice differentiable,
-- increasing, strictly convex, Cᵢ 0 = 0); V S A x ≥ 0 is the value coalition S creates with
-- assets A, V ∅ A x = 0, V S A twice differentiable and concave; the marginal return vⁱ(S, A |
-- x) = ∂V/∂xᵢ vanishes for i ∉ S, investments are complementary, V is superadditive and
-- marginal returns increase with the coalition and its assets.
private structure HartMooreModel (I 𝒜 : Type*) [Fintype I] [DecidableEq I] [Fintype 𝒜]
    [DecidableEq 𝒜] where
  -- The investment bounds.
  xbar : I → ℝ
  xbar_pos : ∀ i, 0 < xbar i
  -- The investment costs.
  C : I → ℝ → ℝ
  C_contDiff : ∀ i, ContDiff ℝ 2 (C i)
  C_mono : ∀ i, MonotoneOn (C i) (Set.Icc 0 (xbar i))
  C_strictConvex : ∀ i, StrictConvexOn ℝ (Set.Icc 0 (xbar i)) (C i)
  C_zero : ∀ i, C i 0 = 0
  -- The coalitional value function.
  V : Finset I → Finset 𝒜 → (I → ℝ) → ℝ
  V_contDiff : ∀ S A, ContDiff ℝ 2 (V S A)
  V_nonneg : ∀ S A x, (∀ i, x i ∈ Set.Icc 0 (xbar i)) → 0 ≤ V S A x
  V_empty : ∀ A x, V ∅ A x = 0
  V_concave : ∀ S A, ConcaveOn ℝ {x | ∀ i, x i ∈ Set.Icc 0 (xbar i)} (V S A)
  marginal_eq_zero : ∀ S A x i, i ∉ S →
    deriv (fun t => V S A (Function.update x i t)) (x i) = 0
  complementary : ∀ S A x i j, (∀ k, x k ∈ Set.Icc 0 (xbar k)) → j ≠ i →
    0 ≤ deriv (fun s => deriv (fun t => V S A (Function.update (Function.update x j s) i t))
      (Function.update x j s i)) (x j)
  superadditive : ∀ S S' A A' x, (∀ k, x k ∈ Set.Icc 0 (xbar k)) → S' ⊆ S → A' ⊆ A →
    V S' A' x + V (S \ S') (A \ A') x ≤ V S A x
  marginal_mono : ∀ S S' A A' x i, (∀ k, x k ∈ Set.Icc 0 (xbar k)) → S' ⊆ S → A' ⊆ A →
    deriv (fun t => V S' A' (Function.update x i t)) (x i) ≤
      deriv (fun t => V S A (Function.update x i t)) (x i)

namespace HartMooreModel

variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]

-- Investment box Π [0, x̄ᵢ].
private def investmentBox (M : HartMooreModel I 𝒜) : Set (I → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc 0 (M.xbar i)}

-- Marginal return vⁱ(S, A | x) = ∂V(S, A | x)/∂xᵢ.
private noncomputable def marginalReturn (M : HartMooreModel I 𝒜) (S : Finset I) (A : Finset 𝒜)
    (x : I → ℝ) (i : I) : ℝ :=
  deriv (fun t => M.V S A (Function.update x i t)) (x i)

-- Ownership allocation: pairwise disjoint asset sets covering all assets.
private def IsOwnership (α : I → Finset 𝒜) : Prop :=
  (∀ i j, i ≠ j → Disjoint (α i) (α j)) ∧ ∀ a, ∃ i, a ∈ α i

-- Shapley weight p(S) = (|S| - 1)! (n - |S|)! / n!.
private noncomputable def shapleyWeight (S : Finset I) : ℝ :=
  (((S.card - 1).factorial * (Fintype.card I - S.card).factorial : ℕ) : ℝ) /
    ((Fintype.card I).factorial : ℝ)

-- Bargaining payoff (Shapley value) Bᵢ(α | x) = Σ_{S ∋ i} p(S) [V(S, α(S) | x) - V(S \ {i}, α(S
-- \ {i}) | x)], where α(S) = ⋃_{j ∈ S} α j.
private noncomputable def bargainingPayoff (M : HartMooreModel I 𝒜) (α : I → Finset 𝒜) (x : I → ℝ)
    (i : I) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset I => i ∈ S), shapleyWeight S *
    (M.V S (S.biUnion α) x - M.V (S.erase i) ((S.erase i).biUnion α) x)

-- Investment equilibrium: x is a Nash equilibrium of the game in which agent i chooses xᵢ ∈ [0,
-- x̄ᵢ] to maximize Bᵢ(α | x) - Cᵢ(xᵢ).
private def IsInvestmentEquilibrium (M : HartMooreModel I 𝒜) (α : I → Finset 𝒜) (x : I → ℝ) :
    Prop :=
  x ∈ M.investmentBox ∧ ∀ i, ∀ t ∈ Set.Icc 0 (M.xbar i),
    M.bargainingPayoff α (Function.update x i t) i - M.C i t ≤
      M.bargainingPayoff α x i - M.C i (x i)

-- Total surplus V(I, 𝒜 | x) - Σ Cᵢ(xᵢ).
private noncomputable def totalSurplus (M : HartMooreModel I 𝒜) (x : I → ℝ) : ℝ :=
  M.V Finset.univ Finset.univ x - ∑ i, M.C i (x i)

-- First best: maximizes total surplus over the investment box.
private def IsFirstBest (M : HartMooreModel I 𝒜) (x : I → ℝ) : Prop :=
  x ∈ M.investmentBox ∧ ∀ y ∈ M.investmentBox, M.totalSurplus y ≤ M.totalSurplus x

-- Optimal ownership: total surplus at the equilibrium investments is maximal among all
-- ownership allocations.
private def IsOptimalOwnership (M : HartMooreModel I 𝒜) (α : I → Finset 𝒜) : Prop :=
  IsOwnership α ∧ ∀ x, M.IsInvestmentEquilibrium α x → ∀ α', IsOwnership α' →
    ∀ x', M.IsInvestmentEquilibrium α' x' → M.totalSurplus x' ≤ M.totalSurplus x

-- Definition 1 (strictly complementary assets). Each asset is unproductive without the other.
private def StrictlyComplementaryAssets (M : HartMooreModel I 𝒜) (am an : 𝒜) : Prop :=
  am ≠ an ∧ ∀ S A x, x ∈ M.investmentBox → am ∈ A → an ∈ A → ∀ j ∈ S,
    M.marginalReturn S (Finset.erase A am) x j =
        M.marginalReturn S (Finset.erase (Finset.erase A am) an) x j ∧
      M.marginalReturn S (Finset.erase A an) x j =
        M.marginalReturn S (Finset.erase (Finset.erase A am) an) x j

-- Definition 2 (indispensable agent). In coalitions without i, the asset a affects no marginal
-- return.
private def IsIndispensable (M : HartMooreModel I 𝒜) (i : I) (a : 𝒜) : Prop :=
  ∀ S A x, x ∈ M.investmentBox → i ∉ S → a ∈ A → ∀ j ∈ S,
    M.marginalReturn S A x j = M.marginalReturn S (Finset.erase A a) x j

-- Definition 3 (essential agent). In coalitions without i, no asset affects any marginal
-- return.
private def IsEssential (M : HartMooreModel I 𝒜) (i : I) : Prop :=
  ∀ S A x, x ∈ M.investmentBox → i ∉ S → ∀ j ∈ S,
    M.marginalReturn S A x j = M.marginalReturn S ∅ x j

end HartMooreModel

open HartMooreModel in
/-- **Grossman–Hart–Moore property rights theory.**

Let $I$ be a nonempty finite set of $n$ agents and $K$ a finite set of assets. Agent $i$ invests
$e_i\in[0,\bar e_i]$, where $\bar e_i>0$, at cost $C_i(e_i)$, where $C_i$ is twice continuously
differentiable, nondecreasing and strictly convex on $[0,\bar e_i]$, and $C_i(0)=0$; the
investment box is the set of profiles $e$ with every $e_i\in[0,\bar e_i]$. For a coalition
$S\subseteq I$ and assets $B\subseteq K$, the value $V(S,B\mid e)$ is twice continuously
differentiable in $e$, nonnegative and concave on the investment box, with
$V(\emptyset,B\mid e)=0$; write $v^i(S,B\mid e)=\partial V(S,B\mid e)/\partial e_i$. Assume that
$v^i(S,B\mid e)=0$ whenever $i\notin S$; that $\partial v^i(S,B\mid e)/\partial e_j\ge 0$ for
$j\ne i$ on the investment box; and that for $S'\subseteq S$, $B'\subseteq B$ and $e$ in the box,
$V(S',B'\mid e)+V(S\setminus S',B\setminus B'\mid e)\le V(S,B\mid e)$ and
$v^i(S',B'\mid e)\le v^i(S,B\mid e)$. An ownership allocation $\alpha$ assigns to each agent a set
$\alpha(i)\subseteq K$, the sets being pairwise disjoint with union $K$; put
$\alpha(S)=\bigcup_{j\in S}\alpha(j)$. Agent $i$ receives the Shapley payoff
$$\pi_i(\alpha\mid e)=\sum_{S\ni i}p(S)\bigl[V(S,\alpha(S)\mid e)-V(S\setminus\lbrace i\rbrace,
\alpha(S\setminus\lbrace i\rbrace)\mid e)\bigr],\qquad p(S)=\frac{(\lvert S\rvert-1)!\,
(n-\lvert S\rvert)!}{n!}.$$
An investment equilibrium under $\alpha$ is a profile $e$ in the investment box such that, for
every agent $i$, $e_i$ maximizes $\pi_i(\alpha\mid e')-C_i(t)$ over $t\in[0,\bar e_i]$, where $e'$
is $e$ with $e_i$ replaced by $t$. The total surplus is $V(I,K\mid e)-\sum_iC_i(e_i)$; a first
best is a profile in the investment box maximizing it there; and an ownership allocation $\alpha$
is optimal if every investment equilibrium under $\alpha$ has total surplus at least that of every
investment equilibrium under every ownership allocation. Assets $k_1\ne k_2$ are strictly
complementary if $v^j(S,B\setminus\lbrace k_1\rbrace\mid e)=v^j(S,B\setminus\lbrace k_1,k_2\rbrace
\mid e)=v^j(S,B\setminus\lbrace k_2\rbrace\mid e)$ for every coalition $S$, every $j\in S$, every
$B\supseteq\lbrace k_1,k_2\rbrace$ and every $e$ in the investment box. Agent $i$ is
indispensable to the asset $k$ if $v^j(S,B\mid e)=v^j(S,B\setminus\lbrace k\rbrace\mid e)$ for
every coalition $S$ with $i\notin S$, every $j\in S$, every $B\ni k$ and every $e$ in the box,
and essential if $v^j(S,B\mid e)=v^j(S,\emptyset\mid e)$ for every coalition $S$ with $i\notin S$,
every $j\in S$, every $B\subseteq K$ and every $e$ in the box.

Assume that every ownership allocation has exactly one investment equilibrium. Then:

1. (Underinvestment.) For every ownership allocation, its investment equilibrium $e$ and every
   first best $e^*$ satisfy $e_i\le e^*_i$ for every agent $i$.
2. (Complementary assets.) If two assets are strictly complementary, some optimal ownership
   allocation gives both to the same agent.
3. (Indispensable and essential agents.) If agent $i$ is indispensable to the asset $k$, some
   optimal ownership allocation gives $k$ to $i$; if agent $i$ is essential, some optimal
   ownership allocation gives all assets to $i$.

The cited source does not state the clause for an essential agent or the restriction to
ownership allocations in which every asset has one owner; it is part of the statement to prove.

Source: Oliver Hart and John Moore, *Property Rights and the Nature of the Firm*, *Journal of
Political Economy* 98(6):1119–1158, 1990, https://doi.org/10.1086/261729, Section II,
Assumptions 1–6, pp. 1125–1127, and Proposition 1, p. 1130 (underinvestment); Section III, the
definition of an indispensable agent and Proposition 6, p. 1133, and the definition of strictly
complementary assets and Proposition 8, p. 1135.
-/
public theorem_wanted grossman_hart_moore_property_rights {I 𝒜 : Type*} [Fintype I] [Nonempty I]
    [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] (M : HartMooreModel I 𝒜) :
    (∀ α, IsOwnership α → ∃! x, M.IsInvestmentEquilibrium α x) →
    (∀ α x xFB, IsOwnership α → M.IsInvestmentEquilibrium α x → M.IsFirstBest xFB →
      ∀ i, x i ≤ xFB i) ∧
    (∀ am an, M.StrictlyComplementaryAssets am an →
      ∃ α, M.IsOptimalOwnership α ∧ ∃ i, am ∈ α i ∧ an ∈ α i) ∧
    (∀ i a, M.IsIndispensable i a → ∃ α, M.IsOptimalOwnership α ∧ a ∈ α i) ∧
    (∀ i, M.IsEssential i → ∃ α, M.IsOptimalOwnership α ∧ α i = Finset.univ)

end WantedExt.Economics.AgencyContractFoundationsWanted
