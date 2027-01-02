/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.EconomyWithCollateralizedSecurities
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv

/-!
# Fundamental, collateral and liquidity values

In the economy with collateralized securities of Geanakoplos and Zame, a consumer's marginal
utilities at a plan give the consumer's marginal utilities of income, at date $0$ and in each
state at date $1$, and from them the fundamental value of each good, bundle and security: its
marginal utility divided by the marginal utility of income at date $0$. The collateral value of
a good or bundle is its price minus its fundamental value, and the liquidity value of a security
is its price minus its fundamental value.

## Main definitions

* `marginalUtility`, `marginalUtilityOfIncome`: the marginal utility of a good in a state at
  date $1$, and the marginal utility of income in that state.
* `dateZeroMarginalUtility`, `dateZeroMarginalUtilityOfIncome`, `bundleMarginalUtility`,
  `securityMarginalUtility`: the marginal utility of a date-$0$ good, the marginal utility of
  income at date $0$, and the marginal utilities of a date-$0$ bundle and of a security.
* `goodFundamentalValue`, `bundleFundamentalValue`, `securityFundamentalValue`: fundamental
  values.
* `goodCollateralValue`, `bundleCollateralValue`, `liquidityValue`: collateral and liquidity
  values.
* `leveragedPurchasePrice`, `leveragedPurchaseFundamentalValue`: the price and the fundamental
  value of a leveraged purchase.
* `IsFinanciallyInterior`: the assumptions on a consumer's plan under which the source defines
  them.

## Main results

* `marginalUtilityOfIncome_eq_of_isCollateralEquilibrium`: at a collateral equilibrium with
  nonnegative collateral bundles, for a consumer whose plan is financially interior, the marginal
  utilities of income do not depend on the good used to compute them.

## Implementation notes

Bundles, prices, plans, deliveries and required collateral are those of
`Domains/Economics/EconomyWithCollateralizedSecurities.lean`, where securities are indexed by
`Fin J`, security $j$ having promise $A_j$ and collateral bundle $c_j$, and spots are
`Option (Fin S)`, with `none` the date-$0$ spot. The definitions take the data as they are and
impose none of the standing assumptions of that economy. They do not go through
`WantedExt.Economics.economy_with_collateralized_securities`, which takes the source's standing
assumptions as arguments, because they need none of them. A partial derivative is `lineDeriv`: the
derivative at $0$ of the utility along the line through the plan in the direction of one good,
which is `0` when that derivative does not exist. A marginal utility of income is computed with a
good chosen among those the definition allows, and is `0` when there is none; values divided by
a marginal utility of income of `0` are `0`, by the convention `x / 0 = 0`.

## References

* [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework*
  (Section 4, pp. 456–459)][geanakoplos2014collateral]
-/

@[expose] public noncomputable section

open WantedExt.Economics Filter Topology

namespace Domains.Economics.CollateralValues

variable {S L J : ℕ}

/-- **Marginal utility of a future good.** With $S$ states at date $1$ and $L$ commodities at each
spot, let $u$ be a utility on bundles, which give an amount of each commodity at the date-$0$
spot and in each state, and let $x$ be a bundle. For a state $s$ and a commodity $k$, the marginal
utility of good $sk$ is the partial derivative

$$MU_{sk} = \frac{\partial u(x)}{\partial x_{sk}},$$

the derivative at $t = 0$ of $u(x + t\,\delta_{sk})$, where $\delta_{sk}$ is the bundle with one
unit of commodity $k$ in state $s$ and nothing else. It is $0$ when that derivative does not
exist.

Source: introduced here, for every bundle, for the marginal utility of [J. Geanakoplos and
W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 4,
p. 457)][geanakoplos2014collateral], which is defined there at the consumption of a financially
interior plan of a collateral equilibrium. -/
def marginalUtility (u : CommodityBundle S L → ℝ) (x : CommodityBundle S L) (s : Fin S)
    (k : Fin L) : ℝ :=
  lineDeriv ℝ u x (Pi.single (some s) (Pi.single k 1))

open scoped Classical in
/-- **Marginal utility of income in a future state.** With $S$ states at date $1$ and $L$
commodities at each spot, let $u$ be a utility on bundles, $p$ commodity prices, positive in
every coordinate, and $x$ a bundle. For a state $s$, the marginal utility of income in state $s$
is

$$\mu_s = \frac{MU_{s\ell}}{p_{s\ell}}$$

for a commodity $\ell$ with $x_{s\ell} > 0$, where $MU_{s\ell}$ is the partial derivative of $u$ at
$x$ in good $s\ell$ (`marginalUtility`) and $p_{s\ell}$ is the price of commodity $\ell$ in state
$s$. One such commodity is chosen, and $\mu_s = 0$ when there is none. If $p$ are the commodity
prices of a collateral equilibrium of an economy with nonnegative collateral bundles, and $u$ and
$x$ are the utility and the consumption of a consumer whose plan there is financially interior for
$u$ (`IsFinanciallyInterior`), then the value does not depend on the commodity chosen
(`marginalUtilityOfIncome_eq_of_isCollateralEquilibrium`).

Source: introduced here, for all prices and bundles, for the marginal utility of income of
[J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 4,
p. 457)][geanakoplos2014collateral], which is defined there at the prices and the consumption of
a financially interior plan of a collateral equilibrium. -/
def marginalUtilityOfIncome (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L)
    (x : CommodityBundle S L) (s : Fin S) : ℝ :=
  if h : ∃ ℓ, 0 < x (some s) ℓ then
    marginalUtility u x s h.choose / p.val (some s) h.choose
  else 0

/-- **Marginal utility of a date-0 good.** With $S$ states at date $1$ and $L$ commodities at each
spot, let $F_s$ be linear durability maps, so that $F_s(z)$ is what is left in state $s$ of a
bundle $z$ of commodities held at date $0$, let $u$ be a utility on bundles, $p$ commodity prices,
positive in every coordinate, and $x$ a bundle. For a commodity $k$, the marginal utility of the
date-$0$ good $0k$ is

$$MU_{0k} = \frac{\partial u(x)}{\partial x_{0k}} + \sum_{s=1}^S \mu_s\, p_s \cdot F_s(\delta_k),$$

where the partial derivative is taken as in `marginalUtility`, $\mu_s$ is the marginal utility of
income in state $s$ (`marginalUtilityOfIncome`), $p_s$ is the price vector in state $s$ and
$\delta_k$ is one unit of commodity $k$: good $0k$ is worth its utility at date $0$ and the
income from selling what is left of it in each state.

Source: introduced here, for all prices and bundles, for the marginal utility of a date-$0$ good
of [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 4,
p. 457)][geanakoplos2014collateral], which is defined there at the prices and the consumption of
a financially interior plan of a collateral equilibrium. -/
def dateZeroMarginalUtility (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L) (x : CommodityBundle S L)
    (k : Fin L) : ℝ :=
  lineDeriv ℝ u x (Pi.single none (Pi.single k 1)) +
    ∑ s, marginalUtilityOfIncome u p x s * (p.val (some s) ⬝ᵥ F s (Pi.single k 1))

open scoped Classical in
/-- **Marginal utility of income at date 0.** With $S$ states at date $1$, $L$ commodities at each
spot and $J$ securities, let $F_s$ be linear durability maps, $c_j$ the collateral bundle of
security $j$, $u$ a utility on bundles, $p$ commodity prices, positive in every coordinate, and
$(x, \varphi, \psi)$ a plan, with consumption $x$, purchases $\varphi$ and sales $\psi$ of the
securities. Let $\operatorname{Coll}(\psi) = \sum_j \psi_j c_j$ be the collateral the sales
require. The marginal utility of income at date $0$ is

$$\mu_0 = \frac{MU_{0\ell}}{p_{0\ell}}$$

for a commodity $\ell$ with $x_{0\ell} > \operatorname{Coll}(\psi)_\ell$, where $MU_{0\ell}$ is
the marginal utility of the date-$0$ good $0\ell$ (`dateZeroMarginalUtility`) and $p_{0\ell}$ its
price. One such commodity is chosen, and $\mu_0 = 0$ when there is none. If $p$ are the commodity
prices of a collateral equilibrium of an economy with durability maps $F_s$ and collateral bundles
$c_j \ge 0$, and $u$ and $(x, \varphi, \psi)$ are the utility and the plan of a consumer there, the
plan being financially interior for $u$ (`IsFinanciallyInterior`), then the value does not depend
on the commodity chosen (`marginalUtilityOfIncome_eq_of_isCollateralEquilibrium`).

Source: introduced here, for all prices and plans, for the marginal utility of income at date $0$
of [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 4,
p. 457)][geanakoplos2014collateral], which is defined there at the prices and a financially
interior plan of a collateral equilibrium. -/
def dateZeroMarginalUtilityOfIncome (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (c : Fin J → Fin L → ℝ) (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L)
    (a : CollateralPlan S L J) : ℝ :=
  if h : ∃ ℓ, requiredCollateral c a.sales ℓ < a.consumption none ℓ then
    dateZeroMarginalUtility F u p a.consumption h.choose / p.val none h.choose
  else 0

/-- **Marginal utility of a date-0 bundle.** With $S$ states at date $1$ and $L$ commodities at
each spot, let $F_s$ be linear durability maps, $u$ a utility on bundles, $p$ commodity prices,
positive in every coordinate, and $x$ a bundle. For a bundle $y$ of the $L$ commodities, the
marginal utility of $y$ at date $0$ is

$$MU_{0y} = \sum_{k=1}^L MU_{0k}\, y_k,$$

where $MU_{0k}$ is the marginal utility of the date-$0$ good $0k$ (`dateZeroMarginalUtility`).

Source: introduced here, for every bundle $y$ and all prices and bundles $x$, for the marginal
utility of a bundle of [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic
framework* (Section 4, p. 457)][geanakoplos2014collateral], which is defined there for
nonnegative bundles $y$, at the prices and the consumption of a financially interior plan of a
collateral equilibrium. -/
def bundleMarginalUtility (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L) (x : CommodityBundle S L)
    (y : Fin L → ℝ) : ℝ :=
  ∑ k, dateZeroMarginalUtility F u p x k * y k

/-- **Marginal utility of a collateralized security.** With $S$ states at date $1$, $L$
commodities at each spot and $J$ securities, let $F_s$ be linear durability maps, $A_j$ the
promise of security $j$, a function of the state and the commodity prices, $c_j$ its collateral
bundle, $u$ a utility on bundles, $p$ commodity prices, positive in every coordinate, and $x$ a
bundle. The marginal utility of security $j$ is that of its deliveries,

$$MU_j = \sum_{s=1}^S \mu_s \operatorname{Del}(j, s, p),$$

where $\mu_s$ is the marginal utility of income in state $s$ (`marginalUtilityOfIncome`) and
$\operatorname{Del}(j, s, p) = \min(A_j(s, p), p_s \cdot F_s(c_j))$ is what one share of security
$j$ delivers in state $s$.

Source: introduced here, for all prices and bundles, for the marginal utility of a security of
[J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 4,
pp. 457–458)][geanakoplos2014collateral], which is defined there at the prices and the
consumption of a financially interior plan of a collateral equilibrium. -/
def securityMarginalUtility (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (A : Fin J → Fin S × CommodityPrices S L → ℝ) (c : Fin J → Fin L → ℝ)
    (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L) (x : CommodityBundle S L)
    (j : Fin J) : ℝ :=
  ∑ s, marginalUtilityOfIncome u p x s * securityDelivery F A c j s p

/-- **Fundamental value of a collateralized security.** With $S$ states at date $1$, $L$
commodities at each spot and $J$ securities, let $F_s$ be linear durability maps, $A_j$ the
promise and $c_j$ the collateral bundle of security $j$, $u$ a utility on bundles, $p$ commodity
prices, positive in every coordinate, and $(x, \varphi, \psi)$ a plan. The fundamental value of
security $j$ is

$$FV_j = \frac{MU_j}{\mu_0},$$

where $MU_j$ is its marginal utility at $x$ (`securityMarginalUtility`) and $\mu_0$ is the marginal
utility of income at date $0$ (`dateZeroMarginalUtilityOfIncome`); it is $0$ when $\mu_0 = 0$.

Source: introduced here, for all prices and plans, for the fundamental value of a security of
[J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 4,
p. 458)][geanakoplos2014collateral], which is defined there at the prices and a financially
interior plan of a collateral equilibrium. -/
def securityFundamentalValue (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (A : Fin J → Fin S × CommodityPrices S L → ℝ) (c : Fin J → Fin L → ℝ)
    (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L) (a : CollateralPlan S L J)
    (j : Fin J) : ℝ :=
  securityMarginalUtility F A c u p a.consumption j / dateZeroMarginalUtilityOfIncome F c u p a

/-- **Fundamental value of a date-0 good.** With $S$ states at date $1$, $L$ commodities at each
spot and $J$ securities, let $F_s$ be linear durability maps, $c_j$ the collateral bundle of
security $j$, $u$ a utility on bundles, $p$ commodity prices, positive in every coordinate, and
$(x, \varphi, \psi)$ a plan. The fundamental value of the date-$0$ good $0k$ is

$$FV_{0k} = \frac{MU_{0k}}{\mu_0},$$

where $MU_{0k}$ is its marginal utility at $x$ (`dateZeroMarginalUtility`) and $\mu_0$ is the
marginal utility of income at date $0$ (`dateZeroMarginalUtilityOfIncome`); it is $0$ when
$\mu_0 = 0$.

Source: introduced here, for all prices and plans, for the fundamental value of a date-$0$ good
of [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 4,
p. 458)][geanakoplos2014collateral], which is defined there at the prices and a financially
interior plan of a collateral equilibrium. -/
def goodFundamentalValue (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (c : Fin J → Fin L → ℝ)
    (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L) (a : CollateralPlan S L J)
    (k : Fin L) : ℝ :=
  dateZeroMarginalUtility F u p a.consumption k / dateZeroMarginalUtilityOfIncome F c u p a

/-- **Fundamental value of a date-0 bundle.** With $S$ states at date $1$, $L$ commodities at each
spot and $J$ securities, let $F_s$ be linear durability maps, $c_j$ the collateral bundle of
security $j$, $u$ a utility on bundles, $p$ commodity prices, positive in every coordinate, and
$(x, \varphi, \psi)$ a plan. The fundamental value of a bundle $y$ of the $L$ commodities at
date $0$ is

$$FV_{0y} = \frac{MU_{0y}}{\mu_0},$$

where $MU_{0y}$ is its marginal utility at $x$ (`bundleMarginalUtility`) and $\mu_0$ is the
marginal utility of income at date $0$ (`dateZeroMarginalUtilityOfIncome`); it is $0$ when
$\mu_0 = 0$.

Source: introduced here, for every bundle $y$ and all prices and plans, for the fundamental value
of a bundle of [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework*
(Section 4, p. 458)][geanakoplos2014collateral], which is defined there for nonnegative bundles
$y$, at the prices and a financially interior plan of a collateral equilibrium. -/
def bundleFundamentalValue (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (c : Fin J → Fin L → ℝ)
    (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L) (a : CollateralPlan S L J)
    (y : Fin L → ℝ) : ℝ :=
  bundleMarginalUtility F u p a.consumption y / dateZeroMarginalUtilityOfIncome F c u p a

/-- **Collateral value of a date-0 good.** With $S$ states at date $1$, $L$ commodities at each
spot and $J$ securities, let $F_s$ be linear durability maps, $c_j$ the collateral bundle of
security $j$, $u$ a utility on bundles, $p$ commodity prices, positive in every coordinate, and
$(x, \varphi, \psi)$ a plan. The collateral value of the date-$0$ good $0k$ is

$$CV_{0k} = p_{0k} - FV_{0k},$$

its price minus its fundamental value (`goodFundamentalValue`).

Source: introduced here, for all prices and plans, for the collateral value of a date-$0$ good of
[J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 4,
p. 458)][geanakoplos2014collateral], which is defined there at the prices and a financially
interior plan of a collateral equilibrium. -/
def goodCollateralValue (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (c : Fin J → Fin L → ℝ)
    (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L) (a : CollateralPlan S L J)
    (k : Fin L) : ℝ :=
  p.val none k - goodFundamentalValue F c u p a k

/-- **Collateral value of a date-0 bundle.** With $S$ states at date $1$, $L$ commodities at each
spot and $J$ securities, let $F_s$ be linear durability maps, $c_j$ the collateral bundle of
security $j$, $u$ a utility on bundles, $p$ commodity prices, positive in every coordinate, and
$(x, \varphi, \psi)$ a plan. The collateral value of a bundle $y$ of the $L$ commodities at date
$0$ is

$$CV_{0y} = p_0 \cdot y - FV_{0y},$$

its cost at the date-$0$ prices $p_0$ minus its fundamental value (`bundleFundamentalValue`).

Source: introduced here, for every bundle $y$ and all prices and plans, for the collateral value
of a bundle of [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework*
(Section 4, p. 458)][geanakoplos2014collateral], which is defined there for nonnegative bundles
$y$, at the prices and a financially interior plan of a collateral equilibrium. -/
def bundleCollateralValue (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (c : Fin J → Fin L → ℝ)
    (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L) (a : CollateralPlan S L J)
    (y : Fin L → ℝ) : ℝ :=
  p.val none ⬝ᵥ y - bundleFundamentalValue F c u p a y

/-- **Liquidity value of a collateralized security.** With $S$ states at date $1$, $L$
commodities at each spot and $J$ securities, let $F_s$ be linear durability maps, $A_j$ the
promise and $c_j$ the collateral bundle of security $j$, $u$ a utility on bundles, $p$ commodity
prices, positive in every coordinate, $q$ security prices and $(x, \varphi, \psi)$ a plan. The
liquidity value of security $j$ is

$$LV_j = q_j - FV_j,$$

its price minus its fundamental value (`securityFundamentalValue`).

Source: introduced here, for all prices and plans, for the liquidity value of a security of
[J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 4,
p. 458)][geanakoplos2014collateral], which is defined there at the prices and a financially
interior plan of a collateral equilibrium. -/
def liquidityValue (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (A : Fin J → Fin S × CommodityPrices S L → ℝ) (c : Fin J → Fin L → ℝ)
    (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L) (q : SecurityPrices J)
    (a : CollateralPlan S L J) (j : Fin J) : ℝ :=
  q.val j - securityFundamentalValue F A c u p a j

/-- **Price of a leveraged purchase.** With $L$ commodities at each spot and $J$ securities, let
$c_j$ be the collateral bundle of security $j$, $p$ commodity prices and $q$ security prices. The
leveraged purchase of the bundle $c_j$ through the sale of security $j$ has price

$$p_0 \cdot c_j - q_j,$$

the down payment: the cost of the bundle at the date-$0$ prices $p_0$ minus what the sale brings.

Source: introduced here, for all prices, for the price of a leveraged purchase of
[J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 4,
p. 459)][geanakoplos2014collateral], which is defined there at the prices of a collateral
equilibrium. -/
def leveragedPurchasePrice {S : ℕ} (c : Fin J → Fin L → ℝ) (p : CommodityPrices S L)
    (q : SecurityPrices J) (j : Fin J) : ℝ :=
  p.val none ⬝ᵥ c j - q.val j

/-- **Fundamental value of a leveraged purchase.** With $S$ states at date $1$, $L$ commodities
at each spot and $J$ securities, let $F_s$ be linear durability maps, $A_j$ the promise and $c_j$
the collateral bundle of security $j$, $u$ a utility on bundles, $p$ commodity prices, positive
in every coordinate, and $(x, \varphi, \psi)$ a plan. The leveraged purchase of the bundle $c_j$
through the sale of security $j$ has fundamental value

$$FV_{0c_j} - FV_j,$$

the fundamental value of the bundle (`bundleFundamentalValue`) minus that of the security
(`securityFundamentalValue`).

Source: introduced here, for all prices and plans, for the fundamental value of a leveraged
purchase of [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework*
(Section 4, p. 459)][geanakoplos2014collateral], which is defined there at the prices and a
financially interior plan of a collateral equilibrium. -/
def leveragedPurchaseFundamentalValue (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (A : Fin J → Fin S × CommodityPrices S L → ℝ) (c : Fin J → Fin L → ℝ)
    (u : CommodityBundle S L → ℝ) (p : CommodityPrices S L) (a : CollateralPlan S L J)
    (j : Fin J) : ℝ :=
  bundleFundamentalValue F c u p a (c j) - securityFundamentalValue F A c u p a j

/-- **Financially interior plan.** With $S$ states at date $1$, $L$ commodities at each spot and
$J$ securities, let $c_j$ be the collateral bundle of security $j$ and $u$ a utility on bundles.
A plan $(x, \varphi, \psi)$, with consumption $x$, purchases $\varphi$ and sales $\psi$, is
financially interior for $u$ when

* $x_t > 0$ at every spot $t$: $x_t$ is nonnegative and nonzero;
* $x_0 > \operatorname{Coll}(\psi)$: the date-$0$ consumption $x_0$ is at least the collateral
  $\operatorname{Coll}(\psi) = \sum_j \psi_j c_j$ that the sales require, and differs from it;
* $u$ is continuously differentiable at $x$.

Here $>$ between bundles means $\ge$ and $\ne$, as in the source.

Source: introduced here, for every plan, for the financially interior plans of [J. Geanakoplos
and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 4,
pp. 456–457)][geanakoplos2014collateral], where the plans of a collateral equilibrium that meet
the first two conditions are called financially interior and the third is assumed with them. -/
def IsFinanciallyInterior {S : ℕ} (c : Fin J → Fin L → ℝ) (u : CommodityBundle S L → ℝ)
    (a : CollateralPlan S L J) : Prop :=
  (∀ t, 0 < a.consumption t) ∧ requiredCollateral c a.sales < a.consumption none ∧
    ContDiffAt ℝ 1 u a.consumption

/-! ### First-order conditions -/

-- A plan stays in the budget set when it moves a little along a direction `w` that keeps its
-- date-0 cost, changes the spending in each state by the value there of what the date-0 change
-- leaves, and changes only coordinates that are positive and, at date 0, above the collateral.
theorem eventually_mem_collateralBudgetSet {F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)}
    {A : Fin J → Fin S × CommodityPrices S L → ℝ} {c : Fin J → Fin L → ℝ}
    {e : CommodityBundle S L} {p : CommodityPrices S L} {q : SecurityPrices J}
    {a : CollateralPlan S L J} (ha : a ∈ collateralBudgetSet F A c e p q)
    (w : CommodityBundle S L) (hpos : ∀ t k, w t k ≠ 0 → 0 < a.consumption t k)
    (hcoll : ∀ k, w none k ≠ 0 → requiredCollateral c a.sales k < a.consumption none k)
    (h0 : p.val none ⬝ᵥ w none = 0)
    (hs : ∀ s, p.val (some s) ⬝ᵥ w (some s) = p.val (some s) ⬝ᵥ F s (w none)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (⟨a.consumption + t • w, a.purchases, a.sales⟩ : CollateralPlan S L J) ∈
      collateralBudgetSet F A c e p q := by
  obtain ⟨hx, hφ, hψ, hb0, hcol, hbs⟩ := ha
  have hpos' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ t' k, 0 ≤ a.consumption t' k + t * w t' k := by
    refine Filter.eventually_all.2 fun t' => Filter.eventually_all.2 fun k => ?_
    by_cases hw : w t' k = 0
    · exact Filter.Eventually.of_forall fun t => by simpa [hw] using hx t' k
    · have hcont : Continuous fun t : ℝ => a.consumption t' k + t * w t' k := by fun_prop
      exact ((hcont.tendsto 0).eventually_const_lt (by simpa using hpos t' k hw)).mono
        fun t ht => ht.le
  have hcoll' : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ k, requiredCollateral c a.sales k ≤ a.consumption none k + t * w none k := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hw : w none k = 0
    · exact Filter.Eventually.of_forall fun t => by simpa [hw] using hcol k
    · have hcont : Continuous fun t : ℝ => a.consumption none k + t * w none k := by fun_prop
      exact ((hcont.tendsto 0).eventually_const_lt (by simpa using hcoll k hw)).mono
        fun t ht => ht.le
  filter_upwards [hpos', hcoll'] with t h1 h2
  refine ⟨fun t' k => by simpa using h1 t' k, hφ, hψ, ?_, fun k => by simpa using h2 k,
    fun s => ?_⟩
  · simpa [dotProduct_add, dotProduct_smul, h0] using hb0
  · have := hbs s
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hs s] at this ⊢
    linarith

-- In a state, an optimal plan gives the same marginal utility per unit of price to any two goods
-- it consumes.
theorem marginalUtility_div_eq {F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)}
    {A : Fin J → Fin S × CommodityPrices S L → ℝ} {c : Fin J → Fin L → ℝ}
    {e : CommodityBundle S L} {p : CommodityPrices S L} {q : SecurityPrices J}
    {u : CommodityBundle S L → ℝ} {a : CollateralPlan S L J}
    (ha : a ∈ collateralBudgetSet F A c e p q)
    (hopt : ∀ b ∈ collateralBudgetSet F A c e p q, u b.consumption ≤ u a.consumption)
    (hu : DifferentiableAt ℝ u a.consumption) (s : Fin S) {ℓ ℓ' : Fin L}
    (hℓ : 0 < a.consumption (some s) ℓ) (hℓ' : 0 < a.consumption (some s) ℓ') :
    marginalUtility u a.consumption s ℓ / p.val (some s) ℓ =
      marginalUtility u a.consumption s ℓ' / p.val (some s) ℓ' := by
  have hp : ∀ k, p.val (some s) k ≠ 0 := fun k => (p.2 _ k).ne'
  let g : Fin L → ℝ :=
    (p.val (some s) ℓ')⁻¹ • Pi.single ℓ' 1 - (p.val (some s) ℓ)⁻¹ • Pi.single ℓ 1
  let w : CommodityBundle S L := Pi.single (some s) g
  have hwnone : w none = 0 := by simp [w]
  have hw := eventually_mem_collateralBudgetSet ha w ?_ ?_ ?_ ?_
  · have h : fderiv ℝ u a.consumption w = 0 :=
      IsMaxOn.hasLineDerivAt_eq_zero
        (s := {y | (⟨y, a.purchases, a.sales⟩ : CollateralPlan S L J) ∈
          collateralBudgetSet F A c e p q})
        (fun y hy => hopt ⟨y, a.purchases, a.sales⟩ hy) (hu.hasFDerivAt.hasLineDerivAt w) hw
    simp only [w, g, Pi.single_sub, Pi.single_smul, map_sub, map_smul, smul_eq_mul] at h
    simp only [marginalUtility, hu.lineDeriv_eq_fderiv, div_eq_inv_mul]
    linarith
  · intro t k hk
    rcases t with _ | s'
    · simp [hwnone] at hk
    · by_cases hs' : s' = s
      · subst hs'
        by_cases hk' : k = ℓ'
        · simpa [hk'] using hℓ'
        · by_cases hk'' : k = ℓ
          · simpa [hk''] using hℓ
          · simp [w, g, hk', hk''] at hk
      · simp [w, hs'] at hk
  · intro k hk
    simp [hwnone] at hk
  · simp [hwnone]
  · intro s'
    rw [hwnone, map_zero, dotProduct_zero]
    by_cases hs' : s' = s
    · subst hs'
      simp [w, g, dotProduct_sub, dotProduct_smul, hp]
    · simp [w, hs']

-- At date 0, an optimal plan that consumes some good in every state gives the same marginal
-- utility per unit of price to any two date-0 goods it holds beyond the collateral.
theorem dateZeroMarginalUtility_div_eq {F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)}
    {A : Fin J → Fin S × CommodityPrices S L → ℝ} {c : Fin J → Fin L → ℝ}
    {e : CommodityBundle S L} {p : CommodityPrices S L} {q : SecurityPrices J}
    {u : CommodityBundle S L → ℝ} {a : CollateralPlan S L J} (hc : ∀ j, 0 ≤ c j)
    (ha : a ∈ collateralBudgetSet F A c e p q)
    (hopt : ∀ b ∈ collateralBudgetSet F A c e p q, u b.consumption ≤ u a.consumption)
    (hu : DifferentiableAt ℝ u a.consumption) (hx : ∀ s, ∃ ℓ, 0 < a.consumption (some s) ℓ)
    {ℓ ℓ' : Fin L} (hℓ : requiredCollateral c a.sales ℓ < a.consumption none ℓ)
    (hℓ' : requiredCollateral c a.sales ℓ' < a.consumption none ℓ') :
    dateZeroMarginalUtility F u p a.consumption ℓ / p.val none ℓ =
      dateZeroMarginalUtility F u p a.consumption ℓ' / p.val none ℓ' := by
  have hp : ∀ t k, p.val t k ≠ 0 := fun t k => (p.2 t k).ne'
  have hcoll0 : 0 ≤ requiredCollateral c a.sales :=
    Finset.sum_nonneg fun j _ => smul_nonneg (ha.2.2.1 j) (hc j)
  -- A good consumed in each state, the one the marginal utility of income there uses.
  let m : Fin S → Fin L := fun s => (hx s).choose
  have hm : ∀ s, 0 < a.consumption (some s) (m s) := fun s => (hx s).choose_spec
  have hμ : ∀ s, marginalUtilityOfIncome u p a.consumption s =
      marginalUtility u a.consumption s (m s) / p.val (some s) (m s) := fun s => by
    rw [marginalUtilityOfIncome, dite_eq_left (hx s)]
  let v : Fin L → ℝ := (p.val none ℓ')⁻¹ • Pi.single ℓ' 1 - (p.val none ℓ)⁻¹ • Pi.single ℓ 1
  let r : Fin S → ℝ := fun s => (p.val (some s) ⬝ᵥ F s v) / p.val (some s) (m s)
  let w : CommodityBundle S L :=
    Pi.single none v + ∑ s, Pi.single (some s) (r s • Pi.single (m s) 1)
  have hwnone : w none = v := by
    simp [w, Finset.sum_apply]
  have hwsome : ∀ s, w (some s) = r s • Pi.single (m s) 1 := fun s => by
    simp [w, Finset.sum_apply, Pi.single_apply]
  have hv : ∀ k, v k ≠ 0 → k = ℓ ∨ k = ℓ' := fun k hk => by
    by_contra hne
    rw [not_or] at hne
    simp [v, hne.1, hne.2] at hk
  have hw := eventually_mem_collateralBudgetSet ha w ?_ ?_ ?_ ?_
  · have h : fderiv ℝ u a.consumption w = 0 :=
      IsMaxOn.hasLineDerivAt_eq_zero
        (s := {y | (⟨y, a.purchases, a.sales⟩ : CollateralPlan S L J) ∈
          collateralBudgetSet F A c e p q})
        (fun y hy => hopt ⟨y, a.purchases, a.sales⟩ hy) (hu.hasFDerivAt.hasLineDerivAt w) hw
    simp only [w, v, map_add, map_sum, Pi.single_sub, Pi.single_smul, map_sub, map_smul,
      smul_eq_mul] at h
    have key : ∀ s, r s * fderiv ℝ u a.consumption (Pi.single (some s) (Pi.single (m s) 1)) =
        (p.val none ℓ')⁻¹ * (marginalUtilityOfIncome u p a.consumption s *
            (p.val (some s) ⬝ᵥ F s (Pi.single ℓ' 1))) -
          (p.val none ℓ)⁻¹ * (marginalUtilityOfIncome u p a.consumption s *
            (p.val (some s) ⬝ᵥ F s (Pi.single ℓ 1))) := fun s => by
      rw [hμ s]
      simp only [r, v, marginalUtility, hu.lineDeriv_eq_fderiv, map_sub, map_smul,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun s _ => key s, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at h
    simp only [dateZeroMarginalUtility, hu.lineDeriv_eq_fderiv, div_eq_inv_mul]
    linear_combination (-1 : ℝ) * h
  · intro t k hk
    rcases t with _ | s
    · rw [hwnone] at hk
      rcases hv k hk with rfl | rfl
      · exact (hcoll0 k).trans_lt hℓ
      · exact (hcoll0 k).trans_lt hℓ'
    · rw [hwsome] at hk
      by_cases hks : k = m s
      · subst hks
        exact hm s
      · simp [hks] at hk
  · intro k hk
    rw [hwnone] at hk
    rcases hv k hk with rfl | rfl
    · exact hℓ
    · exact hℓ'
  · rw [hwnone]
    simp [v, dotProduct_sub, dotProduct_smul, hp]
  · intro s
    rw [hwsome, hwnone]
    simp only [r, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    field_simp [hp]

/-! ### Marginal utilities of income -/

/-- **The marginal utilities of income do not depend on the good used.** In an economy with
collateralized securities with $S$ states at date $1$, $L$ commodities at each spot, $I$
consumers and $J$ securities, let $F_s$ be linear durability maps, $e^i$ the endowment and $u^i$
the utility of consumer $i$, and $A_j$ the promise and $c_j \ge 0$ the collateral bundle of
security $j$. Let $p, q$ and plans $(x^i, \varphi^i, \psi^i)$ form a collateral equilibrium, and
let the plan of consumer $i$ be financially interior (`IsFinanciallyInterior`). Then for every
state $s$ and every commodity $\ell$ with $x^i_{s\ell} > 0$,

$$\mu^i_s = \frac{MU^i_{s\ell}}{p_{s\ell}},$$

and for every commodity $\ell$ with $x^i_{0\ell} > \operatorname{Coll}(\psi^i)_\ell$,

$$\mu^i_0 = \frac{MU^i_{0\ell}}{p_{0\ell}},$$

where $\mu^i_s$ and $\mu^i_0$ are the marginal utilities of income of consumer $i$ in state $s$
and at date $0$ (`marginalUtilityOfIncome`, `dateZeroMarginalUtilityOfIncome`), $MU^i_{s\ell}$ and
$MU^i_{0\ell}$ are the marginal utilities of goods $s\ell$ and $0\ell$ (`marginalUtility`,
`dateZeroMarginalUtility`) and $\operatorname{Coll}(\psi^i) = \sum_j \psi^i_j c_j$. Hence these
marginal utilities of income can be computed with any good the definitions allow.

Source: [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework*
(Section 4, p. 457)][geanakoplos2014collateral], where it is stated without proof for economies
that meet the source's standing assumptions, at equilibria where the plan of every consumer is
financially interior; here only the collateral bundles are assumed nonnegative and only the plan
of consumer $i$ financially interior, and the proof uses only that $u^i$ is differentiable at
$x^i$. -/
theorem marginalUtilityOfIncome_eq_of_isCollateralEquilibrium {I : ℕ}
    {F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)} {e : Fin I → CommodityBundle S L}
    {u : Fin I → CommodityBundle S L → ℝ} {A : Fin J → Fin S × CommodityPrices S L → ℝ}
    {c : Fin J → Fin L → ℝ} {p : CommodityPrices S L} {q : SecurityPrices J}
    {a : Fin I → CollateralPlan S L J} (hc : ∀ j, 0 ≤ c j)
    (h : isCollateralEquilibrium F e u A c p q a) {i : Fin I}
    (hi : IsFinanciallyInterior c (u i) (a i)) :
    (∀ s ℓ, 0 < (a i).consumption (some s) ℓ →
      marginalUtilityOfIncome (u i) p (a i).consumption s =
        marginalUtility (u i) (a i).consumption s ℓ / p.val (some s) ℓ) ∧
    ∀ ℓ, requiredCollateral c (a i).sales ℓ < (a i).consumption none ℓ →
      dateZeroMarginalUtilityOfIncome F c (u i) p (a i) =
        dateZeroMarginalUtility F (u i) p (a i).consumption ℓ / p.val none ℓ := by
  obtain ⟨hx, -, hu⟩ := hi
  have hu' : DifferentiableAt ℝ (u i) (a i).consumption := hu.differentiableAt one_ne_zero
  refine ⟨fun s ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
  · have hex : ∃ ℓ, 0 < (a i).consumption (some s) ℓ := ⟨ℓ, hℓ⟩
    rw [marginalUtilityOfIncome, dite_eq_left hex]
    exact marginalUtility_div_eq (h.1 i) (h.2.2.2 i) hu' s hex.choose_spec hℓ
  · have hex : ∃ ℓ, requiredCollateral c (a i).sales ℓ < (a i).consumption none ℓ := ⟨ℓ, hℓ⟩
    rw [dateZeroMarginalUtilityOfIncome, dite_eq_left hex]
    refine dateZeroMarginalUtility_div_eq hc (h.1 i) (h.2.2.2 i) hu' (fun s => ?_)
      hex.choose_spec hℓ
    obtain ⟨-, l, hl⟩ := Pi.lt_def.1 (hx (some s))
    exact ⟨l, by simpa using hl⟩

end Domains.Economics.CollateralValues
