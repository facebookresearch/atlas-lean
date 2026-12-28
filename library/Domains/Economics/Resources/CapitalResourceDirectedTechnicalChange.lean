/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Bounds.Defs

/-!
# Directed technical change in a capital–resource economy

`capitalResourceDirectedTechnicalChange` pairs the production-side predicate with the
balanced-growth predicate. Only the latter uses the remaining equilibrium conditions `C`.
-/

@[expose] public section

namespace WantedExt.Economics.CapitalResourceDirectedTechnicalChangeWanted

/-- Paths of the economy (real-valued extensions of paths on nonnegative time):
output `Y`, capital `K`, resource extraction `R`, resource stock `H`, numbers of capital
and resource varieties `n` and `m`, the capital- and resource-intensive goods `capitalGood`
and `resourceGood`, rental rate `r`, resource price `q`, output price `outputPrice`; for capital
variety `j` at time `t` its output `capitalVariety t j`, input `capitalInput t j` and price
`capitalPrice t j`, likewise `resourceVariety`, `resourceInput` and `resourcePrice` for resource
varieties; and a set `otherEndogenous` of further endogenous paths. -/
structure EconomyPath where
  Y : ℝ → ℝ
  K : ℝ → ℝ
  R : ℝ → ℝ
  H : ℝ → ℝ
  n : ℝ → ℝ
  m : ℝ → ℝ
  capitalGood : ℝ → ℝ
  resourceGood : ℝ → ℝ
  r : ℝ → ℝ
  q : ℝ → ℝ
  outputPrice : ℝ → ℝ
  capitalVariety : ℝ → ℝ → ℝ
  resourceVariety : ℝ → ℝ → ℝ
  capitalInput : ℝ → ℝ → ℝ
  resourceInput : ℝ → ℝ → ℝ
  capitalPrice : ℝ → ℝ → ℝ
  resourcePrice : ℝ → ℝ → ℝ
  otherEndogenous : Set (ℝ → ℝ)

/-- The final-output CES aggregator
$\big(\gamma a^{(\sigma-1)/\sigma} + (1-\gamma) b^{(\sigma-1)/\sigma}\big)^{\sigma/(\sigma-1)}$
of goods `a` and `b`, used on positive goods. -/
noncomputable def ces (γ σ a b : ℝ) : ℝ :=
  (γ * a ^ ((σ - 1) / σ) + (1 - γ) * b ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- The CES aggregator $\big(\int_0^v y(j)^\beta\,dj\big)^{1/\beta}$ of a continuum
of intermediate varieties $j \in [0, v]$ with quantities $y(j)$. -/
noncomputable def varietyAggregate (β v : ℝ) (y : ℝ → ℝ) : ℝ :=
  (∫ j in (0 : ℝ)..v, (y j) ^ β) ^ (1 / β)

/-- Capital or resource augmentation $v(t)^{(1-\beta)/\beta}$ from the number
of varieties $v(t)$. -/
noncomputable def augmentation (β : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (v t) ^ ((1 - β) / β)

/-- The intensive-output function
$f(x) = \big(\gamma x^{(\sigma-1)/\sigma} + 1 - \gamma\big)^{\sigma/(\sigma-1)}$
of the augmented ratio $x$. -/
noncomputable def intensiveOutput (γ σ x : ℝ) : ℝ :=
  (γ * x ^ ((σ - 1) / σ) + 1 - γ) ^ (σ / (σ - 1))

/-- The augmented capital–resource ratio $N(t) K(t) / (M(t) R(t))$,
with $N = n^{(1-\beta)/\beta}$ and $M = m^{(1-\beta)/\beta}$. -/
noncomputable def augmentedRatio (β : ℝ) (p : EconomyPath) (t : ℝ) : ℝ :=
  augmentation β p.n t * p.K t / (augmentation β p.m t * p.R t)

/-- The proportional growth rate $\dot z(t)/z(t)$, the derivative taken within
nonnegative time (the right derivative at zero); uses require differentiability and
a nonzero level. -/
noncomputable def growthRate (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin z (Set.Ici 0) t / z t

/-- The rate of capital-augmenting technical progress: the growth rate
of $n(t)^{(1-\beta)/\beta}$. -/
noncomputable def capitalProgress (β : ℝ) (p : EconomyPath) (t : ℝ) : ℝ :=
  growthRate (augmentation β p.n) t

/-- The rate of resource-augmenting technical progress: the growth rate
of $m(t)^{(1-\beta)/\beta}$. -/
noncomputable def resourceProgress (β : ℝ) (p : EconomyPath) (t : ℝ) : ℝ :=
  growthRate (augmentation β p.m) t

/-- Discounted revenue $\int_0^\infty q(t) A(t) e^{-\int_0^t r(s)\,ds}\,dt$ from
costless extraction $A$; the equilibrium conditions require the discount integral and
this infinite-horizon integral to exist. -/
noncomputable def discountedRevenue (r q A : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), q t * A t * Real.exp (-(∫ s in (0 : ℝ)..t, r s))

/-- Admissible extraction for initial stock $H_0$: $A(t) \ge 0$ for $t \ge 0$,
$A$ integrable on $(0, \infty)$ with $\int_0^\infty A\,dt \le H_0$, and finite present value:
$q(t) A(t) e^{-\int_0^t r(s)\,ds}$ integrable on $(0, \infty)$. -/
def AdmissibleExtraction (H₀ : ℝ) (r q A : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ A t) ∧
  MeasureTheory.IntegrableOn A (Set.Ioi 0) ∧
  (∫ t in Set.Ioi (0 : ℝ), A t) ≤ H₀ ∧
  MeasureTheory.IntegrableOn
    (fun t => q t * A t * Real.exp (-(∫ s in (0 : ℝ)..t, r s))) (Set.Ioi 0)

/-- The production-side equilibrium conditions at every time $t \ge 0$:
$0 < \gamma < 1$, $0 < \beta < 1$, $0 < \sigma < 1$; $K$, $R$, $n$, $m$, both goods, $r$ and
$q$ positive and $H \ge 0$; output is `ces` of the two goods, each good the `varietyAggregate`
of its varieties on $[0, n(t)]$ or $[0, m(t)]$; each variety's output is nonnegative, its input
equals its output and its price is $r/\beta$ or $q/\beta$; capital inputs integrate to $K(t)$
and resource inputs to $R(t)$; $\dot H = -R$; $R$ is admissible (`AdmissibleExtraction` with
stock $H(0)$) and maximizes `discountedRevenue` among admissible paths; the output price is $1$;
with augmentations $N$, $M$, augmented ratio $x$ and intensive output $f$:
$Y = \mathrm{ces}(\gamma, \sigma, NK, MR)$, $f(x) = Y/(MR)$, $r = \beta N f'(x)$,
$q = \beta M (1-\gamma) f(x)^{1/\sigma}$ and $\dot q/q = r$; the variety and input integrals
are interval-integrable, $r$ is interval-integrable on each $[0, t]$, $f$ is differentiable
at $x(t)$, and $q$, $N$, $M$ are differentiable within nonnegative time. -/
structure ProductionConditions (γ β σ : ℝ) (p : EconomyPath) : Prop where
  gamma_bounds : 0 < γ ∧ γ < 1
  beta_bounds : 0 < β ∧ β < 1
  sigma_bounds : 0 < σ ∧ σ < 1
  interior : ∀ t ∈ Set.Ici (0 : ℝ),
    0 < p.K t ∧ 0 < p.R t ∧ 0 < p.n t ∧ 0 < p.m t ∧
    0 < p.capitalGood t ∧ 0 < p.resourceGood t ∧ 0 < p.r t ∧ 0 < p.q t
  stock_nonnegative : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ p.H t
  final_output : ∀ t ∈ Set.Ici (0 : ℝ),
    p.Y t = ces γ σ (p.capitalGood t) (p.resourceGood t)
  capital_integrable : ∀ t ∈ Set.Ici (0 : ℝ),
    IntervalIntegrable (fun j => (p.capitalVariety t j) ^ β)
      MeasureTheory.volume 0 (p.n t)
  resource_integrable : ∀ t ∈ Set.Ici (0 : ℝ),
    IntervalIntegrable (fun j => (p.resourceVariety t j) ^ β)
      MeasureTheory.volume 0 (p.m t)
  capital_aggregate : ∀ t ∈ Set.Ici (0 : ℝ),
    p.capitalGood t = varietyAggregate β (p.n t) (p.capitalVariety t)
  resource_aggregate : ∀ t ∈ Set.Ici (0 : ℝ),
    p.resourceGood t = varietyAggregate β (p.m t) (p.resourceVariety t)
  capital_monopolies : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j ∈ Set.Icc 0 (p.n t),
    0 ≤ p.capitalVariety t j ∧
    p.capitalInput t j = p.capitalVariety t j ∧ p.capitalPrice t j = p.r t / β
  resource_monopolies : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j ∈ Set.Icc 0 (p.m t),
    0 ≤ p.resourceVariety t j ∧
    p.resourceInput t j = p.resourceVariety t j ∧ p.resourcePrice t j = p.q t / β
  capital_input_integrable : ∀ t ∈ Set.Ici (0 : ℝ),
    IntervalIntegrable (p.capitalInput t) MeasureTheory.volume 0 (p.n t)
  resource_input_integrable : ∀ t ∈ Set.Ici (0 : ℝ),
    IntervalIntegrable (p.resourceInput t) MeasureTheory.volume 0 (p.m t)
  capital_clearing : ∀ t ∈ Set.Ici (0 : ℝ),
    (∫ j in (0 : ℝ)..p.n t, p.capitalInput t j) = p.K t
  resource_clearing : ∀ t ∈ Set.Ici (0 : ℝ),
    (∫ j in (0 : ℝ)..p.m t, p.resourceInput t j) = p.R t
  stock_law : ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt p.H (-p.R t) (Set.Ici 0) t
  discount_integrable : ∀ t ∈ Set.Ici (0 : ℝ),
    IntervalIntegrable p.r MeasureTheory.volume 0 t
  extraction_admissible : AdmissibleExtraction (p.H 0) p.r p.q p.R
  extraction_optimal : IsGreatest
    (discountedRevenue p.r p.q '' {A | AdmissibleExtraction (p.H 0) p.r p.q A})
    (discountedRevenue p.r p.q p.R)
  numeraire : ∀ t ∈ Set.Ici (0 : ℝ), p.outputPrice t = 1
  augmented_output : ∀ t ∈ Set.Ici (0 : ℝ),
    p.Y t = ces γ σ (augmentation β p.n t * p.K t)
      (augmentation β p.m t * p.R t)
  intensive_identity : ∀ t ∈ Set.Ici (0 : ℝ),
    intensiveOutput γ σ (augmentedRatio β p t) =
      p.Y t / (augmentation β p.m t * p.R t)
  intensive_differentiable : ∀ t ∈ Set.Ici (0 : ℝ),
    DifferentiableAt ℝ (intensiveOutput γ σ) (augmentedRatio β p t)
  rental_rate : ∀ t ∈ Set.Ici (0 : ℝ),
    p.r t = β * augmentation β p.n t *
      deriv (intensiveOutput γ σ) (augmentedRatio β p t)
  resource_price : ∀ t ∈ Set.Ici (0 : ℝ),
    p.q t = β * augmentation β p.m t * (1 - γ) *
      (intensiveOutput γ σ (augmentedRatio β p t)) ^ (1 / σ)
  price_differentiable : ∀ t ∈ Set.Ici (0 : ℝ),
    DifferentiableWithinAt ℝ p.q (Set.Ici 0) t
  hotelling : ∀ t ∈ Set.Ici (0 : ℝ), growthRate p.q t = p.r t
  capital_progress_differentiable : ∀ t ∈ Set.Ici (0 : ℝ),
    DifferentiableWithinAt ℝ (augmentation β p.n) (Set.Ici 0) t
  resource_progress_differentiable : ∀ t ∈ Set.Ici (0 : ℝ),
    DifferentiableWithinAt ℝ (augmentation β p.m) (Set.Ici 0) t

/-- A finite constant proportional growth rate on the times when a path is active.
The derivative is taken within nonnegative time for the real-valued extension. -/
def ConstantGrowthOn (z : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ g : ℝ, ∀ t ∈ S, z t ≠ 0 ∧ HasDerivWithinAt z (g * z t) (Set.Ici 0) t

/-- The aggregate endogenous levels: $Y$, $K$, $R$, $H$, $n$, $m$, the two goods,
$r$, $q$, the output price, the augmentations $n^{(1-\beta)/\beta}$ and $m^{(1-\beta)/\beta}$,
the augmented ratio $x$ and the intensive output $f(x)$. -/
noncomputable def aggregatePaths (γ β σ : ℝ) (p : EconomyPath) : Set (ℝ → ℝ) :=
  {p.Y, p.K, p.R, p.H, p.n, p.m, p.capitalGood, p.resourceGood,
    p.r, p.q, p.outputPrice, augmentation β p.n, augmentation β p.m, augmentedRatio β p,
    fun t => intensiveOutput γ σ (augmentedRatio β p t)}

/-- Every aggregate and additional endogenous level has a finite constant growth
rate; each individual variety's
output, input and price does so on its active times, with a rate allowed to depend
on the variety. Derived growth rates themselves are rates, not additional levels. -/
def BalancedGrowthConditions (γ β σ : ℝ) (p : EconomyPath) : Prop :=
  (∀ z ∈ aggregatePaths γ β σ p ∪ p.otherEndogenous,
    ConstantGrowthOn z (Set.Ici 0)) ∧
  (∀ j : ℝ, 0 ≤ j → ∀ z ∈
    ({fun t => p.capitalVariety t j, fun t => p.capitalInput t j,
      fun t => p.capitalPrice t j} : Set (ℝ → ℝ)),
    ConstantGrowthOn z {t | 0 ≤ t ∧ j ≤ p.n t}) ∧
  (∀ j : ℝ, 0 ≤ j → ∀ z ∈
    ({fun t => p.resourceVariety t j, fun t => p.resourceInput t j,
      fun t => p.resourcePrice t j} : Set (ℝ → ℝ)),
    ConstantGrowthOn z {t | 0 ≤ t ∧ j ≤ p.m t})

/-- Specify the capital–resource economy with directed technical change of
Corrado Di Maria and Simone Valente, "Hicks meets Hotelling: the direction of technical
change in capital–resource economies", Environment and Development Economics
13(6) (2008), 691–717, https://doi.org/10.1017/S1355770X08004567,
Section 3, equations (3)–(20), and the definition of balanced growth immediately
before Proposition 1 (p. 701).

The first predicate is exactly the production-side conditions: CES final
and variety output, linear patent-monopoly technologies and prices, market
clearing, costless finite-stock extraction maximizing discounted revenue,
numeraire output, time-varying varieties, augmentation, intensive output, factor
prices and the Hotelling rule. Capital and resource progress are the growth
rates of `augmentation β p.n` and `augmentation β p.m`.

The second predicate is balanced growth: the first predicate, the supplied
remaining competitive-equilibrium conditions `C`, and finite constant growth
of every endogenous level. Thus full competitive equilibrium is represented by
the conjunction of the production predicate and `C`; household and research
equations are supplied through `C`. No existence claim for equilibrium paths is
made. `otherEndogenous` lists every additional endogenous level used by `C`.
Time is nonnegative, $0 < \gamma < 1$, $0 < \beta < 1$ and $0 < \sigma < 1$.
Capital, extraction, numbers of varieties, goods and factor prices are positive;
individual variety outputs and inputs and resource stocks are nonnegative.
All displayed integrals are integrable.
Extraction is optimized over nonnegative feasible paths with finite present
value. Time derivatives are within nonnegative time; individual varieties use
real-valued extensions and impose growth only at active times. Balanced-growth
levels are nonzero so proportional growth is defined. -/
def capitalResourceDirectedTechnicalChange (γ β σ : ℝ)
    (C : EconomyPath → Prop) :
    { predicates : (EconomyPath → Prop) × (EconomyPath → Prop) //
      (∀ p, predicates.1 p ↔ ProductionConditions γ β σ p) ∧
      (∀ p, predicates.2 p ↔ predicates.1 p ∧ C p ∧ BalancedGrowthConditions γ β σ p) } :=
  ⟨(ProductionConditions γ β σ,
    fun p => ProductionConditions γ β σ p ∧ C p ∧ BalancedGrowthConditions γ β σ p),
    fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end WantedExt.Economics.CapitalResourceDirectedTechnicalChangeWanted
