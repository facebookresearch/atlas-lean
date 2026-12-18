/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# General binomial collateral economy

Fostel and Geanakoplos's general binomial model of collateral equilibrium has a finite tree of
states; finitely many investors with utilities, discount factors, subjective probabilities,
endowments, initial assets and production; and one-period debt contracts, each backed by one asset
and delivering the smaller of its promise and the value of its collateral. This module defines the
primitives of such an economy and the model's conditions on them, prices and plans, expected
utility, delivery, the loan-to-value ratios, margins and leverage of contracts, the aggregate sales
volume, the loan-to-value ratios of assets and investors, budget sets and collateral equilibria.

## Main definitions

* `Primitives`, `EconomyConditions`: the data of an economy and the model's conditions on them.
* `Specification.ofPrimitives`: the specification built from any primitives.
* `generalBinomialCollateralEconomy`: that specification, for primitives that satisfy the
  conditions.

## Implementation notes

The specification never uses the conditions, so `Specification.ofPrimitives` builds it from any
primitives, and `generalBinomialCollateralEconomy`, whose statement takes primitives with a proof
of the conditions, is that specification. The other declarations move unchanged from the wanted
module and have no docstrings, so they get no pages.

## References

* [A. Fostel and J. Geanakoplos, *Leverage and default in binomial economies: a complete
  characterization* (§4.1, pp. 25–28; §4.2, p. 29)][fostel2013leverage]
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace WantedExt.Economics.GeneralBinomialCollateralEconomy

abbrev Goods (L : ℕ) := Fin L → ℝ

abbrev Assets (K : ℕ) := Fin K → ℝ

def nonnegative (L : ℕ) : Set (Goods L) := {x | 0 ≤ x}

structure Primitives (S H J : Type) (L K : ℕ) where
  root : S
  terminal : Set S
  date : S → ℕ
  predecessor : S → S
  successors : S → Finset S
  dividend : S → Matrix (Fin L) (Fin K) ℝ
  utility : H → Goods L → ℝ
  discount : H → ℝ
  probability : H → S → ℝ
  endowment : H → S → Goods L
  initialAssets : H → Assets K
  production : H → {s : S // s ≠ root} → Goods L → Goods L
  feasibleProduction : H → S → Set (Goods L × Assets K)
  issue : J → S
  collateral : J → Fin K
  promise : J → S → Goods L

open Classical in
structure EconomyConditions {S H J : Type} {L K : ℕ} [Fintype H]
    (E : Primitives S H J L K) : Prop where
  date_root : E.date E.root = 0
  predecessor_root : E.predecessor E.root = E.root
  date_step : ∀ s, s ≠ E.root → E.date s = E.date (E.predecessor s) + 1
  successors_exact : ∀ s r, r ∈ E.successors s ↔ r ≠ E.root ∧ E.predecessor r = s
  terminals_exact : ∀ s, s ∈ E.terminal ↔ E.successors s = ∅
  dividend_nonnegative : ∀ s l k, 0 ≤ E.dividend s l k
  utility_differentiable : ∀ h, DifferentiableOn ℝ (E.utility h) (nonnegative L)
  utility_concave : ∀ h, ConcaveOn ℝ (nonnegative L) (E.utility h)
  utility_increasing : ∀ h x x', x ∈ nonnegative L → x' ∈ nonnegative L →
    (∀ l, x' l < x l) → E.utility h x' < E.utility h x
  probability_bounds : ∀ h s, s ≠ E.root → 0 ≤ E.probability h s ∧ E.probability h s ≤ 1
  probability_normalized : ∀ h s, s ∉ E.terminal →
    ∑ r ∈ E.successors s, E.probability h r = 1
  endowment_nonnegative : ∀ h s, E.endowment h s ∈ nonnegative L
  initialAssets_nonnegative : ∀ h, 0 ≤ E.initialAssets h
  goods_present : ∀ s l,
    0 < ∑ h, (E.endowment h s + (E.dividend s).mulVec (E.initialAssets h)) l
  production_nonnegative : ∀ h s x, x ∈ nonnegative L →
    E.production h s x ∈ nonnegative L
  production_concave : ∀ h s, ConcaveOn ℝ (nonnegative L) (E.production h s)
  issue_nonterminal : ∀ j, E.issue j ∉ E.terminal
  promise_nonnegative : ∀ j s, E.promise j s ∈ nonnegative L
  promise_support : ∀ j s, s ∉ E.successors (E.issue j) → E.promise j s = 0

open Classical in
def isBinomial {S H J : Type} {L K : ℕ} (E : Primitives S H J L K) : Prop :=
  ∀ s, s ∉ E.terminal → ∃ up down : S, up ≠ down ∧ E.successors s = {up, down}

structure Prices (S J : Type) (L K : ℕ) where
  goods : S → Goods L
  assets : S → Assets K
  contracts : J → ℝ

def priceSystem {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (P : Prices S J L K) : Prop :=
  (∀ s, 0 ≤ P.goods s) ∧ (∀ s, 0 ≤ P.assets s) ∧
    (∀ s ∈ E.terminal, P.assets s = 0) ∧ (∀ j, 0 ≤ P.contracts j)

structure Plan (S J : Type) (L K : ℕ) where
  productionGoods : S → Goods L
  productionAssets : S → Assets K
  consumption : S → Goods L
  holdings : S → Assets K
  trade : J → ℝ

def pathProbability {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (h : H) (s : S) : ℝ :=
  ∏ n ∈ Finset.range (E.date s), E.probability h (E.predecessor^[n] s)

open Classical in
def expectedUtility {S H J : Type} {L K : ℕ} [Fintype S]
    (E : Primitives S H J L K) (h : H) (A : Plan S J L K) : ℝ :=
  E.utility h (A.consumption E.root) +
    ∑ s ∈ Finset.univ.filter (fun s => s ≠ E.root),
      E.discount h ^ E.date s * pathProbability E h s * E.utility h (A.consumption s)

open Classical in
def delivery {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (P : Prices S J L K) (s : S) (j : J) : ℝ :=
  if s ∈ E.successors (E.issue j) then
    min (dotProduct (P.goods s) (E.promise j s))
      (P.assets s (E.collateral j) +
        dotProduct (P.goods s) (fun l => E.dividend s l (E.collateral j)))
  else 0

abbrev Issued {S H J : Type} {L K : ℕ} (E : Primitives S H J L K) (s : S) :=
  {j : J // E.issue j = s}

abbrev Secured {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (s : S) (k : Fin K) := {j : J // E.issue j = s ∧ E.collateral j = k}

open Classical in
def previousConsumption {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (A : Plan S J L K) (s : S) : Goods L :=
  if s = E.root then 0 else A.consumption (E.predecessor s)

open Classical in
def previousHoldings {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (h : H) (A : Plan S J L K) (s : S) : Assets K :=
  if s = E.root then E.initialAssets h else A.holdings (E.predecessor s)

open Classical in
def productionOutput {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (h : H) (A : Plan S J L K) (s : S) : Goods L :=
  if hs : s = E.root then 0 else E.production h ⟨s, hs⟩ (previousConsumption E A s)

def salesVolume {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (A : Plan S J L K) (s : S) (k : Fin K) : ℝ :=
  ∑' j : Secured E s k, max 0 (A.trade j)

def credit {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (P : Prices S J L K) (A : Plan S J L K) (s : S) (k : Fin K) : ℝ :=
  ∑' j : Secured E s k, max 0 (A.trade j) * P.contracts j

def financingSums {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (P : Prices S J L K) (A : Plan S J L K) (s : S) (k : Fin K) : Prop :=
  Summable (fun j : Secured E s k => max 0 (A.trade j)) ∧
    Summable (fun j : Secured E s k => max 0 (A.trade j) * P.contracts j)

def positiveRatio (a b : ℝ) : Option ℝ := if 0 < b then some (a / b) else none

def loanToValue {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (P : Prices S J L K) (j : J) : Option ℝ :=
  positiveRatio (P.contracts j) (P.assets (E.issue j) (E.collateral j))

def margin {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (P : Prices S J L K) (j : J) : Option ℝ :=
  (loanToValue E P j).map (fun r => 1 - r)

def leverage {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (P : Prices S J L K) (j : J) : Option ℝ :=
  (margin E P j).bind (fun m => positiveRatio 1 m)

open Classical in
def sigma {S H J : Type} {L K : ℕ} [Fintype H] (E : Primitives S H J L K)
    (A : H → Plan S J L K) (s : S) (k : Fin K) : Option ℝ :=
  if ∀ h, Summable (fun j : Secured E s k => max 0 ((A h).trade j)) then
    some (∑ h, salesVolume E (A h) s k)
  else none

open Classical in
def assetLoanToValue {S H J : Type} {L K : ℕ} [Fintype H]
    (E : Primitives S H J L K) (P : Prices S J L K)
    (A : H → Plan S J L K) (s : S) (k : Fin K) : Option ℝ :=
  if ∀ h, financingSums E P (A h) s k then
    positiveRatio (∑ h, credit E P (A h) s k)
      ((∑ h, salesVolume E (A h) s k) * P.assets s k)
  else none

open Classical in
def assetDilutedLoanToValue {S H J : Type} {L K : ℕ} [Fintype H]
    (E : Primitives S H J L K) (P : Prices S J L K)
    (A : H → Plan S J L K) (s : S) (k : Fin K) : Option ℝ :=
  if ∀ h, Summable (fun j : Secured E s k => max 0 ((A h).trade j) * P.contracts j) then
    positiveRatio (∑ h, credit E P (A h) s k) (∑ h, (A h).holdings s k * P.assets s k)
  else none

open Classical in
def investorLoanToValue {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (P : Prices S J L K) (A : Plan S J L K) (s : S) : Option ℝ :=
  if ∀ k, financingSums E P A s k then
    positiveRatio (∑ k, credit E P A s k) (∑ k, salesVolume E A s k * P.assets s k)
  else none

open Classical in
def investorDilutedLoanToValue {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (P : Prices S J L K) (A : Plan S J L K) (s : S) : Option ℝ :=
  if ∀ k, Summable (fun j : Secured E s k => max 0 (A.trade j) * P.contracts j) then
    positiveRatio (∑ k, credit E P A s k) (∑ k, A.holdings s k * P.assets s k)
  else none

open Classical in
def repayment {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (P : Prices S J L K) (A : Plan S J L K) (s : S) : ℝ :=
  if s = E.root then 0 else
    ∑' j : Issued E (E.predecessor s), A.trade j * delivery E P s j

def budgetSet {S H J : Type} {L K : ℕ} (E : Primitives S H J L K)
    (h : H) (P : Prices S J L K) : Set (Plan S J L K) :=
  {A | (∀ s, A.consumption s ∈ nonnegative L ∧ 0 ≤ A.holdings s ∧
      (A.productionGoods s, A.productionAssets s) ∈ E.feasibleProduction h s) ∧
    (∀ s, Summable (fun j : Issued E s => A.trade j * P.contracts j)) ∧
    (∀ s, s ≠ E.root → Summable
      (fun j : Issued E (E.predecessor s) => A.trade j * delivery E P s j)) ∧
    (∀ s k, s ∉ E.terminal → financingSums E P A s k) ∧
    (∀ s,
      dotProduct (P.goods s)
          (A.consumption s - E.endowment h s - productionOutput E h A s - A.productionGoods s) +
        dotProduct (P.assets s)
          (A.holdings s - previousHoldings E h A s - A.productionAssets s) ≤
        dotProduct (P.goods s) ((E.dividend s).mulVec (previousHoldings E h A s)) +
          (∑' j : Issued E s, A.trade j * P.contracts j) - repayment E P A s) ∧
    (∀ s k, s ∉ E.terminal → salesVolume E A s k ≤ A.holdings s k)}

def collateralEquilibria {S H J : Type} {L K : ℕ} [Fintype S] [Fintype H]
    (E : Primitives S H J L K) : Set (Prices S J L K × (H → Plan S J L K)) :=
  {X | priceSystem E X.1 ∧
    (∀ s, (∑ h, ((X.2 h).consumption s - E.endowment h s - productionOutput E h (X.2 h) s -
        (X.2 h).productionGoods s)) =
      ∑ h, (E.dividend s).mulVec (previousHoldings E h (X.2 h) s)) ∧
    (∀ s, s ∉ E.terminal →
      (∑ h, ((X.2 h).holdings s - previousHoldings E h (X.2 h) s -
        (X.2 h).productionAssets s)) = 0) ∧
    (∀ j, (∑ h, (X.2 h).trade j) = 0) ∧
    (∀ h, X.2 h ∈ budgetSet E h X.1) ∧
    (∀ h, IsMaxOn (expectedUtility E h) (budgetSet E h X.1) (X.2 h))}

structure Specification (S H J : Type) (L K : ℕ) where
  primitives : Primitives S H J L K
  isBinomial : Prop
  prices : Set (Prices S J L K)
  expectedUtility : H → Plan S J L K → ℝ
  delivery : Prices S J L K → S → J → ℝ
  loanToValue : Prices S J L K → J → Option ℝ
  margin : Prices S J L K → J → Option ℝ
  leverage : Prices S J L K → J → Option ℝ
  sigma : (H → Plan S J L K) → S → Fin K → Option ℝ
  assetLoanToValue : Prices S J L K → (H → Plan S J L K) → S → Fin K → Option ℝ
  assetDilutedLoanToValue : Prices S J L K → (H → Plan S J L K) → S → Fin K → Option ℝ
  investorLoanToValue : Prices S J L K → Plan S J L K → S → Option ℝ
  investorDilutedLoanToValue : Prices S J L K → Plan S J L K → S → Option ℝ
  budgets : H → Prices S J L K → Set (Plan S J L K)
  equilibria : Set (Prices S J L K × (H → Plan S J L K))

-- These declarations move unchanged from the wanted module, without docstrings; the docstrings of
-- `Specification.ofPrimitives` and `generalBinomialCollateralEconomy` describe them.
attribute [nolint docBlame] Goods Assets nonnegative Primitives Primitives.root
  Primitives.terminal Primitives.date Primitives.predecessor Primitives.successors
  Primitives.dividend Primitives.utility Primitives.discount Primitives.probability
  Primitives.endowment Primitives.initialAssets Primitives.production
  Primitives.feasibleProduction Primitives.issue Primitives.collateral Primitives.promise
  EconomyConditions isBinomial Prices Prices.goods Prices.assets Prices.contracts priceSystem Plan
  Plan.productionGoods Plan.productionAssets Plan.consumption Plan.holdings Plan.trade
  pathProbability expectedUtility delivery Issued Secured previousConsumption previousHoldings
  productionOutput salesVolume credit financingSums positiveRatio loanToValue margin leverage
  sigma assetLoanToValue assetDilutedLoanToValue investorLoanToValue investorDilutedLoanToValue
  repayment budgetSet collateralEquilibria Specification Specification.primitives
  Specification.isBinomial Specification.prices Specification.expectedUtility
  Specification.delivery Specification.loanToValue Specification.margin Specification.leverage
  Specification.sigma Specification.assetLoanToValue Specification.assetDilutedLoanToValue
  Specification.investorLoanToValue Specification.investorDilutedLoanToValue Specification.budgets
  Specification.equilibria

/-- **Specification of a collateral economy from its primitives.** Take the primitives of a
collateral economy. There is a finite set of states with a root $0$, and for every state $s$ a
date $t(s)$, a predecessor $s^*$ and a finite set $S(s)$ of successors, together with a set $S_T$ of
terminal states. Every state $s$ carries a dividend matrix $d_s$ of $K$ assets in $L$ goods. Every
investor $h$ of a finite set has a utility $u_h$ on $\mathbb{R}^L$, a discount factor $\beta_h$,
transition probabilities $\gamma^h_s$, endowments $e^h_s$, initial asset holdings $y^h_{0^*}$,
production functions $F^h_s$ for $s\ne0$ and sets $Z^h_s\subseteq\mathbb R^L\times\mathbb R^K$
of production plans allowed within a period. Every contract $j$ has an issue state $s(j)$, a
collateral asset $k(j)$ and promises $j_s\in\mathbb R^L$. None of the model's conditions on these
primitives is assumed: the dates, predecessors, successors and terminal states need not form a
tree, and nothing is asked of signs, utilities, production, probabilities or promises. This is
the specification built from them.

The economy is binomial when every nonterminal state has exactly two distinct successors.
Admissible prices satisfy $q_s\ge0$, $p_s\ge0$, $\pi_j\ge0$, and $p_s=0$ for $s\in S_T$.
The path probability is
$\bar\gamma_s^h=\prod_{n=0}^{t(s)-1}\gamma^h_{(\mathrm{pred})^n(s)}$, with empty product $1$.
Expected utility is
$U_h(c)=u_h(c_0)+\sum_{s\ne0}\beta_h^{t(s)}\bar\gamma_s^h u_h(c_s)$.
Nonrecourse delivery is
$\delta_s(j)=\min\{q_s\cdot j_s,\ p_{s,k(j)}+q_s\cdot d_s^{k(j)}\}$
for $s\in S(s(j))$, and zero elsewhere.

Let $J_s=\{j:s(j)=s\}$ and $J_s^k=\{j:s(j)=s,\ k(j)=k\}$. For an investor's plan define
$v_{sk}^h=\sum_{j\in J_s^k}\max\{0,\varphi_j^h\}$ and
$a_{sk}^h=\sum_{j\in J_s^k}\max\{0,\varphi_j^h\}\pi_j$.
Aggregate sales volume is $\sigma_s^k=\sum_h v_{sk}^h$.
The contract ratios are $\mathrm{LTV}_j=\pi_j/p_{s(j),k(j)}$,
$m_j=1-\mathrm{LTV}_j$, and leverage $1/m_j$.
The asset ratios are
$\mathrm{LTV}_s^k=(\sum_h a_{sk}^h)/(\sigma_s^k p_{sk})$ and
$\mathrm{DLTV}_s^k=(\sum_h a_{sk}^h)/(\sum_h y_{sk}^h p_{sk})$.
The investor ratios are
$\mathrm{LTV}_s^h=(\sum_k a_{sk}^h)/(\sum_k v_{sk}^h p_{sk})$ and
$\mathrm{DLTV}_s^h=(\sum_k a_{sk}^h)/(\sum_k y_{sk}^h p_{sk})$.
Each ratio is defined, with its stated value, only when its denominator is positive, and is
undefined otherwise. Aggregate sales volume is defined only when each investor's sales sum is
summable. The asset loan-to-value ratio requires each investor's sales and credit sums for that
asset to be summable, and the investor loan-to-value ratio requires both sums for every asset.
The asset diluted ratio requires each investor's credit sum for that asset to be summable, and
the investor diluted ratio requires the credit sum for every asset. Each of these quantities is
undefined when a sum it requires is not summable. Margin is defined only when the contract's
loan-to-value ratio is, and leverage only when, in addition, the margin is positive.

The budget set $B_h(q,p,\pi)$ consists of plans $(z_c,z_y,c,y,\varphi)$ with
$c_s\ge0$, $y_s\ge0$ and $(z_{sc},z_{sy})\in Z_s^h$ at every state, and unrestricted real
contract trades. Issue-proceeds sums $\sum_{j\in J_s}\varphi_j\pi_j$ must be summable at
every state, repayment sums $\sum_{j\in J_{s^*}}\varphi_j\delta_s(j)$ at every nonroot
state, and both sales and credit sums for each asset at every nonterminal state.
At every state the budget inequality is

$$q_s\cdot(c_s-e_s^h-F_s^h(c_{s^*})-z_{sc})+p_s\cdot(y_s-y_{s^*}-z_{sy})
\le q_s\cdot d_s y_{s^*}+\sum_{j\in J_s}\varphi_j\pi_j-\sum_{j\in J_{s^*}}\varphi_j\delta_s(j).$$

At every nonterminal state and for every asset the collateral constraint is
$\sum_{j\in J_s^k}\max\{0,\varphi_j\}\le y_{sk}$.
At the root, predecessor consumption and production output are zero, predecessor holdings
are $y_{0^*}^h$, and repayment is zero.

The collateral-equilibrium set consists of admissible prices and investor plans satisfying
goods clearing at every state,

$$\sum_h(c_s^h-e_s^h-F_s^h(c_{s^*}^h)-z_{sc}^h)=\sum_h d_s y_{s^*}^h,$$

asset clearing at every nonterminal state,

$$\sum_h(y_s^h-y_{s^*}^h-z_{sy}^h)=0,$$

and contract clearing $\sum_h\varphi_j^h=0$ for every contract. Each investor's plan belongs
to $B_h(q,p,\pi)$ and maximizes expected utility there:
$U_h(c')\le U_h(c^h)$ for every alternative plan in $B_h(q,p,\pi)$.
The same root conventions apply to clearing. Equilibrium existence is not a defining condition.

Source: derived here, for the general binomial model of [A. Fostel and J. Geanakoplos,
*Leverage and default in binomial economies: a complete characterization* (§4.1,
pp. 25–28; §4.2, p. 29)][fostel2013leverage], which assumes those conditions on the primitives;
the loan-to-value ratios of an investor are defined here. -/
def Specification.ofPrimitives {S H J : Type} {L K : ℕ} [Fintype S] [Fintype H]
    (E : Primitives S H J L K) : Specification S H J L K where
  primitives := E
  isBinomial := GeneralBinomialCollateralEconomy.isBinomial E
  prices := {P | priceSystem E P}
  expectedUtility := GeneralBinomialCollateralEconomy.expectedUtility E
  delivery := GeneralBinomialCollateralEconomy.delivery E
  loanToValue := GeneralBinomialCollateralEconomy.loanToValue E
  margin := GeneralBinomialCollateralEconomy.margin E
  leverage := GeneralBinomialCollateralEconomy.leverage E
  sigma := GeneralBinomialCollateralEconomy.sigma E
  assetLoanToValue := GeneralBinomialCollateralEconomy.assetLoanToValue E
  assetDilutedLoanToValue := GeneralBinomialCollateralEconomy.assetDilutedLoanToValue E
  investorLoanToValue := GeneralBinomialCollateralEconomy.investorLoanToValue E
  investorDilutedLoanToValue := GeneralBinomialCollateralEconomy.investorDilutedLoanToValue E
  budgets := budgetSet E
  equilibria := collateralEquilibria E

-- `Specification.ofPrimitives` needs no economy conditions; the page's statement assumes them, and
-- keeps the name `hE` of the unused hypothesis.
set_option linter.unusedVariables false in
/-- **General binomial collateral economy.** Given primitives `E` and a proof `hE` of
`EconomyConditions E`, the object is a specification with primitives exactly `E` and the
following price domain, utility, delivery, financing quantities, budgets and equilibrium set.
States `S` and investors `H` are finite; goods and assets are real vectors indexed by `Fin L`
and `Fin K`. The contract type `J` need not be finite.

Write the root as $0$, the predecessor of $s$ as $s^*$, and the terminal set as $S_T$.
The tree satisfies $t(0)=0$, $0^*=0$, $t(s)=t(s^*)+1$ for $s\ne0$,
$r\in S(s)\iff r\ne0\ \text{and}\ r^*=s$, and $s\in S_T\iff S(s)=\emptyset$.
The economy is binomial if and only if every nonterminal state has exactly two distinct
successors. Dividends $d_s^k$, endowments
$e_s^h$ and initial holdings $y_{0^*}^h$ are nonnegative, and
$\sum_h(e_s^h+d_s y_{0^*}^h)\gg0$ at every state. Utilities are differentiable and concave
on the nonnegative orthant, with $u_h(x)>u_h(x')$ whenever every coordinate of $x$ exceeds
that of $x'$. For $s\ne0$, production $F_s^h$ is nonnegative and coordinatewise concave
there. Utility and production are represented on ambient real vector spaces, with these
conditions only on the nonnegative orthant. Feasible intra-period production is a set
$Z_s^h\subseteq\mathbb R^L\times\mathbb R^K$ of signed plans. Assets are perfectly durable;
dividends depend only on the state and asset. Nonroot transition probabilities belong to
$[0,1]$ and sum to one over each nonterminal state's successors. Discount factors are real,
with no additional bound. Each contract has a nonterminal issue state $s(j)$, collateral
$k(j)$ and nonnegative promises $j_s$, zero outside $S(s(j))$.

Admissible prices satisfy $q_s\ge0$, $p_s\ge0$, $\pi_j\ge0$, and $p_s=0$ for $s\in S_T$.
The path probability is
$\bar\gamma_s^h=\prod_{n=0}^{t(s)-1}\gamma^h_{(\mathrm{pred})^n(s)}$, with empty product $1$.
Expected utility is
$U_h(c)=u_h(c_0)+\sum_{s\ne0}\beta_h^{t(s)}\bar\gamma_s^h u_h(c_s)$.
Nonrecourse delivery is
$\delta_s(j)=\min\{q_s\cdot j_s,\ p_{s,k(j)}+q_s\cdot d_s^{k(j)}\}$
for $s\in S(s(j))$, and zero elsewhere; terminal asset prices are zero in this formula too.

Let $J_s=\{j:s(j)=s\}$ and $J_s^k=\{j:s(j)=s,\ k(j)=k\}$. For an investor's plan define
$v_{sk}^h=\sum_{j\in J_s^k}\max\{0,\varphi_j^h\}$ and
$a_{sk}^h=\sum_{j\in J_s^k}\max\{0,\varphi_j^h\}\pi_j$.
Aggregate sales volume is $\sigma_s^k=\sum_h v_{sk}^h$.
The contract ratios are $\mathrm{LTV}_j=\pi_j/p_{s(j),k(j)}$,
$m_j=1-\mathrm{LTV}_j$, and leverage $1/m_j$.
The asset ratios are
$\mathrm{LTV}_s^k=(\sum_h a_{sk}^h)/(\sigma_s^k p_{sk})$ and
$\mathrm{DLTV}_s^k=(\sum_h a_{sk}^h)/(\sum_h y_{sk}^h p_{sk})$.
The investor ratios are
$\mathrm{LTV}_s^h=(\sum_k a_{sk}^h)/(\sum_k v_{sk}^h p_{sk})$ and
$\mathrm{DLTV}_s^h=(\sum_k a_{sk}^h)/(\sum_k y_{sk}^h p_{sk})$.
Each ratio is `some` of its stated value only when its denominator is positive, otherwise
`none`. Aggregate sales volume requires each investor's sales sum to be summable. Asset
LTV requires each investor's sales and credit sums for that asset to be summable; investor
LTV requires both sums for every asset. Asset DLTV requires each investor's credit sum for
that asset to be summable; investor DLTV requires credit summability for every asset.
These quantities return `none` if a required sum is not summable. Margin requires a defined
contract LTV; leverage also requires positive margin.

The budget set $B_h(q,p,\pi)$ consists of plans $(z_c,z_y,c,y,\varphi)$ with
$c_s\ge0$, $y_s\ge0$ and $(z_{sc},z_{sy})\in Z_s^h$ at every state, and unrestricted real
contract trades. Issue-proceeds sums $\sum_{j\in J_s}\varphi_j\pi_j$ must be summable at
every state, repayment sums $\sum_{j\in J_{s^*}}\varphi_j\delta_s(j)$ at every nonroot
state, and both sales and credit sums for each asset at every nonterminal state.
At every state the budget inequality is
$$q_s\cdot(c_s-e_s^h-F_s^h(c_{s^*})-z_{sc})
+p_s\cdot(y_s-y_{s^*}-z_{sy})
\le q_s\cdot d_s y_{s^*}+\sum_{j\in J_s}\varphi_j\pi_j
-\sum_{j\in J_{s^*}}\varphi_j\delta_s(j).$$
At every nonterminal state and for every asset the collateral constraint is
$\sum_{j\in J_s^k}\max\{0,\varphi_j\}\le y_{sk}$.
At the root, predecessor consumption and production output are zero, predecessor holdings
are $y_{0^*}^h$, and repayment is zero because no earlier contract matures at the root.

The collateral-equilibrium set consists of admissible prices and investor plans satisfying
goods clearing at every state,
$$\sum_h(c_s^h-e_s^h-F_s^h(c_{s^*}^h)-z_{sc}^h)=\sum_h d_s y_{s^*}^h,$$
asset clearing at every nonterminal state,
$$\sum_h(y_s^h-y_{s^*}^h-z_{sy}^h)=0,$$
and contract clearing $\sum_h\varphi_j^h=0$ for every contract. Each investor's plan belongs
to $B_h(q,p,\pi)$ and maximizes expected utility there:
$U_h(c')\le U_h(c^h)$ for every alternative plan in $B_h(q,p,\pi)$.
The same root conventions apply to clearing. Equilibrium existence is not a defining condition.

Source: A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete
characterization", Econometrica 83(6):2191–2229, 2015, Section 4.1, pp. 2215–2218,
https://doi.org/10.3982/ECTA11618. -/
@[nolint unusedArguments]
def generalBinomialCollateralEconomy (S H J : Type) (L K : ℕ)
    [Fintype S] [Fintype H] (E : Primitives S H J L K) (hE : EconomyConditions E) :
    {M : Specification S H J L K //
      M.primitives = E ∧
      (M.isBinomial ↔ isBinomial E) ∧
      M.prices = {P | priceSystem E P} ∧
      M.expectedUtility = expectedUtility E ∧
      M.delivery = delivery E ∧
      M.loanToValue = loanToValue E ∧
      M.margin = margin E ∧
      M.leverage = leverage E ∧
      M.sigma = sigma E ∧
      M.assetLoanToValue = assetLoanToValue E ∧
      M.assetDilutedLoanToValue = assetDilutedLoanToValue E ∧
      M.investorLoanToValue = investorLoanToValue E ∧
      M.investorDilutedLoanToValue = investorDilutedLoanToValue E ∧
      M.budgets = budgetSet E ∧
      M.equilibria = collateralEquilibria E} :=
  ⟨Specification.ofPrimitives E, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

end WantedExt.Economics.GeneralBinomialCollateralEconomy
