/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.EconomyWithCollateralizedSecurities

/-!
# Walrasian and GEI equilibrium with durable goods

In the two-date economy with durable goods of Geanakoplos and Zame, goods bought at date $0$
still yield, in each state at date $1$, what is left of them. This file defines, over the
commodities, prices and durability maps of the economy with collateralized securities, the
Walrasian budget set and Walrasian equilibrium, and the budget set and equilibrium with
incomplete markets (GEI) when the securities are claims to units of account that depend on the
state and on prices.

## Main definitions

* `walrasianBudgetSet`, `IsWalrasianEquilibrium`: the Walrasian budget set and Walrasian
  equilibrium with durable goods.
* `geiBudgetSet`, `IsGEIEquilibrium`: the GEI budget set and GEI equilibrium with durable goods.

## Main results

* `collateralBudgetSet_eq`: when every security delivers its promise, the collateral budget set
  is the GEI budget set with the promises as securities, cut down by the collateral requirement.

## Implementation notes

Bundles, prices, plans and the goods that survive to date $1$ are those of the module
`Domains.Economics.EconomyWithCollateralizedSecurities`: `WantedExt.Economics.CommodityBundle`
indexes the spots by `Option (Fin S)`, with `none` the date-$0$ spot,
`WantedExt.Economics.CommodityPrices` holds the prices that are positive in every coordinate,
`WantedExt.Economics.CollateralPlan` holds a consumption bundle with the purchases and the sales of
the securities, and `WantedExt.Economics.survivingGoods` gives the bundle $(0, F(x_0))$. The value
$p \cdot x$ of a bundle sums the values at all spots. The Walrasian budget set is not
`MathlibExt.Economics.Consumer.budgetSet`, as its right side depends on the bundle through the
goods that survive. The definitions take the data as they are: they impose none of the standing
assumptions of the economy with collateralized securities. As in the source, security prices are
any real numbers in a GEI equilibrium; a security is given on the positive prices, the only ones it
is evaluated at.

## References

* [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework*
  (Sections 2.8–2.9, pp. 452–453)][geanakoplos2014collateral]
-/

@[expose] public noncomputable section

open WantedExt.Economics

namespace Domains.Economics.DurableGoodsEquilibrium

variable {S L I J : ℕ}

-- The value `p · x = ∑_t p_t · x_t` of a bundle `x` at commodity prices `p`, over all spots.
@[nolint docBlame]
def bundleValue (p : CommodityPrices S L) (x : CommodityBundle S L) : ℝ :=
  ∑ t, p.val t ⬝ᵥ x t

/-- **Walrasian budget set with durable goods.** With $S$ states at date $1$, $L$ commodities at
each spot and linear durability maps $F_s$, a bundle $x_0$ consumed at date $0$ leaving $F_s(x_0)$
in state $s$, the Walrasian budget set of a consumer with endowment $e$ at commodity prices $p$,
positive in every coordinate, is

$$B^W(e, p) = \bigl\{x \ge 0 : p \cdot x \le p \cdot e + p \cdot (0, F(x_0))\bigr\},$$

where $x$ and $e$ are bundles at the date-$0$ spot and at each state, $x_0$ is the date-$0$ part of
$x$, $(0, F(x_0))$ is the bundle with nothing at date $0$ and $F_s(x_0)$ in each state $s$, and
$p \cdot x$ is the value of $x$ at all spots: the buyer of a bundle at date $0$ also owns what is
left of it in each state.

Source: introduced here, for the Walrasian budget set of [J. Geanakoplos and W. R. Zame,
*Collateral equilibrium, I: a basic framework* (Section 2.8, p. 452)][geanakoplos2014collateral],
where the durability maps meet the standing assumptions of their economy. -/
def walrasianBudgetSet (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (e : CommodityBundle S L)
    (p : CommodityPrices S L) : Set (CommodityBundle S L) :=
  {x | 0 ≤ x ∧ bundleValue p x ≤ bundleValue p e + bundleValue p (survivingGoods F (x none))}

/-- **Walrasian equilibrium with durable goods.** With $S$ states at date $1$, $L$ commodities at
each spot, linear durability maps $F_s$, and consumers $i$ with endowments $e^i$ and utilities
$u^i$ on bundles, commodity prices $p$, positive in every coordinate, and bundles $x^i$ form a
Walrasian equilibrium when

1. commodity markets clear: $\sum_i x^i = \sum_i e^i + \sum_i (0, F(e^i_0))$, where $e^i_0$ is the
   date-$0$ part of $e^i$ and $(0, F(e^i_0))$ is the bundle with nothing at date $0$ and
   $F_s(e^i_0)$ in each state $s$;
2. each $x^i$ is in the Walrasian budget set $B^W(e^i, p)$ (`walrasianBudgetSet`);
3. each $x^i$ maximizes $u^i$ over $B^W(e^i, p)$: $u^i(y) \le u^i(x^i)$ for every $y$ in it.

Source: introduced here, for the Walrasian equilibrium of [J. Geanakoplos and W. R. Zame,
*Collateral equilibrium, I: a basic framework* (Section 2.8, p. 452)][geanakoplos2014collateral],
where the durability maps and the consumers meet the standing assumptions of their economy. -/
def IsWalrasianEquilibrium (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (e : Fin I → CommodityBundle S L) (u : Fin I → CommodityBundle S L → ℝ)
    (p : CommodityPrices S L) (x : Fin I → CommodityBundle S L) : Prop :=
  (∑ i, x i) = (∑ i, e i) + ∑ i, survivingGoods F (e i none) ∧
    (∀ i, x i ∈ walrasianBudgetSet F (e i) p) ∧
    ∀ i, ∀ y ∈ walrasianBudgetSet F (e i) p, u i y ≤ u i (x i)

/-- **GEI budget set with durable goods.** With $S$ states at date $1$, $L$ commodities at each
spot, linear durability maps $F_s$, and $J$ securities, security $j$ a claim to $D^j_s(p)$ units of
account in state $s$ at commodity prices $p$, the GEI budget set of a consumer with endowment $e$
at commodity prices $p$, positive in every coordinate, and security prices $q \in \mathbb{R}^J$
consists of the plans $(x, \varphi, \psi)$, a bundle $x \ge 0$ with purchases $\varphi \ge 0$ and
sales $\psi \ge 0$ of the securities, such that

$$p_0 \cdot x_0 + q \cdot \varphi \le p_0 \cdot e_0 + q \cdot \psi$$

and, in every state $s$,

$$p_s \cdot x_s + \sum_j \psi_j D^j_s(p) \le p_s \cdot e_s + p_s \cdot F_s(x_0)
+ \sum_j \varphi_j D^j_s(p),$$

where $p_t$, $x_t$ and $e_t$ are the parts of $p$, $x$ and $e$ at spot $t$, the date-$0$ spot being
$t = 0$.

Source: introduced here, for the GEI budget set of [J. Geanakoplos and W. R. Zame, *Collateral
equilibrium, I: a basic framework* (Section 2.9, p. 453)][geanakoplos2014collateral], where the
durability maps meet the standing assumptions of their economy. -/
def geiBudgetSet (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (D : Fin J → Fin S × CommodityPrices S L → ℝ) (e : CommodityBundle S L)
    (p : CommodityPrices S L) (q : Fin J → ℝ) : Set (CollateralPlan S L J) :=
  {a | 0 ≤ a.consumption ∧ 0 ≤ a.purchases ∧ 0 ≤ a.sales ∧
    p.val none ⬝ᵥ a.consumption none + q ⬝ᵥ a.purchases ≤
      p.val none ⬝ᵥ e none + q ⬝ᵥ a.sales ∧
    ∀ s, p.val (some s) ⬝ᵥ a.consumption (some s) + ∑ j, a.sales j * D j (s, p) ≤
      p.val (some s) ⬝ᵥ e (some s) + p.val (some s) ⬝ᵥ F s (a.consumption none) +
        ∑ j, a.purchases j * D j (s, p)}

/-- **GEI equilibrium with durable goods.** With $S$ states at date $1$, $L$ commodities at each
spot, linear durability maps $F_s$, consumers $i$ with endowments $e^i$ and utilities $u^i$ on
bundles, and $J$ securities, security $j$ a claim to $D^j_s(p)$ units of account in state $s$ at
commodity prices $p$, commodity prices $p$, positive in every coordinate, security prices
$q \in \mathbb{R}^J$ and plans $(x^i, \varphi^i, \psi^i)$, a bundle with purchases and sales of the
securities, form a GEI equilibrium when

1. commodity markets clear: $\sum_i x^i = \sum_i e^i + \sum_i (0, F(e^i_0))$, where $e^i_0$ is the
   date-$0$ part of $e^i$ and $(0, F(e^i_0))$ is the bundle with nothing at date $0$ and
   $F_s(e^i_0)$ in each state $s$;
2. security markets clear: $\sum_i \varphi^i = \sum_i \psi^i$;
3. each plan $(x^i, \varphi^i, \psi^i)$ is in the GEI budget set of consumer $i$ at $p$ and $q$
   (`geiBudgetSet`);
4. each plan maximizes $u^i$ over that budget set: $u^i(x) \le u^i(x^i)$ for every plan
   $(x, \varphi, \psi)$ in it.

Source: introduced here, for the GEI equilibrium of [J. Geanakoplos and W. R. Zame, *Collateral
equilibrium, I: a basic framework* (Section 2.9, p. 453)][geanakoplos2014collateral], where the
durability maps and the consumers meet the standing assumptions of their economy. -/
def IsGEIEquilibrium (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (e : Fin I → CommodityBundle S L) (u : Fin I → CommodityBundle S L → ℝ)
    (D : Fin J → Fin S × CommodityPrices S L → ℝ) (p : CommodityPrices S L) (q : Fin J → ℝ)
    (a : Fin I → CollateralPlan S L J) : Prop :=
  (∑ i, (a i).consumption) = (∑ i, e i) + ∑ i, survivingGoods F (e i none) ∧
    (∑ i, (a i).purchases) = ∑ i, (a i).sales ∧
    (∀ i, a i ∈ geiBudgetSet F D (e i) p q) ∧
    ∀ i, ∀ b ∈ geiBudgetSet F D (e i) p q, u i b.consumption ≤ u i (a i).consumption

/-- **Collateral and GEI budget sets.** With $S$ states at date $1$, $L$ commodities at each spot,
linear durability maps $F_s$, and $J$ collateralized securities, security $j$ promising
$A_j(s, p)$ in state $s$ at commodity prices $p$ and backed by a collateral bundle $c_j$, suppose
that at the commodity prices $p$ every security delivers its promise in every state, that is,
$\min(A_j(s, p), p_s \cdot F_s(c_j)) = A_j(s, p)$. Then, at any nonnegative security prices $q$,
a plan $(x, \varphi, \psi)$ is in the collateral budget set of a consumer with endowment $e$ exactly
when it is in the GEI budget set with the promises $A_j$ as securities and its date-$0$ bundle
covers the required collateral, $x_0 \ge \sum_j \psi_j c_j$.

Source: derived here from the observation in [J. Geanakoplos and W. R. Zame, *Collateral
equilibrium, I: a basic framework* (Section 2.9, p. 453)][geanakoplos2014collateral] that, unlike
the collateral budget set, the GEI budget set imposes no collateral requirement at date $0$ and has
each security deliver its promise; the source makes it for economies that meet its standing
assumptions. -/
theorem collateralBudgetSet_eq (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (A : Fin J → Fin S × CommodityPrices S L → ℝ) (c : Fin J → Fin L → ℝ)
    (e : CommodityBundle S L) (p : CommodityPrices S L) (q : SecurityPrices J)
    (h : ∀ j s, securityDelivery F A c j s p = A j (s, p)) :
    collateralBudgetSet F A c e p q =
      {a | a ∈ geiBudgetSet F A e p q.val ∧ requiredCollateral c a.sales ≤ a.consumption none} := by
  ext a
  simp only [collateralBudgetSet, geiBudgetSet, portfolioDelivery, h, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h₅⟩
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h₅⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

end Domains.Economics.DurableGoodsEquilibrium
