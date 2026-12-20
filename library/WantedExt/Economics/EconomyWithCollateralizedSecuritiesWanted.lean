/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.EconomyWithCollateralizedSecurities

/-!
# Economy with collateralized securities: wanted statements

The existence theorem of Geanakoplos and Zame for the economy with collateralized securities of
`Domains.Economics.EconomyWithCollateralizedSecurities`: every such economy that meets the
source's standing assumptions has a collateral equilibrium.

## References

* [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework*
  (Section 3, Theorem 1, p. 454)][geanakoplos2014collateral]
-/

@[expose] public section

namespace WantedExt.Economics

/-- **Existence of collateral equilibrium.** Every economy with collateralized securities
satisfying Assumptions 1–3 has a collateral equilibrium. Let there be $S \ge 1$ states at date $1$,
$L \ge 1$ commodities at each spot, $I \ge 1$ consumers and $J$ securities, with linear durability
maps $F_s$, an endowment $e^i$ and a utility $u^i$ for each consumer $i$, and a promise $A_j$ and a
collateral bundle $c_j$ for each security $j$, under the standing conditions of
`economy_with_collateralized_securities`:

* the map $(s, x_0) \mapsto F_s(x_0)$ is continuous, and each $F_s$ maps nonnegative bundles to
  nonnegative bundles;
* each promise $A_j$ is continuous and nonnegative on the states and the commodity prices that are
  positive in every coordinate, and each collateral bundle $c_j$ is nonnegative;
* (Assumption 1) the aggregate endowment $e = \sum_i e^i$, together with what remains at date $1$ of
  its date-$0$ part, $e + (0, F(e_0))$, is positive in every coordinate;
* (Assumption 2) each endowment $e^i$ is nonnegative and nonzero;
* (Assumption 3) each utility $u^i$ is continuous, quasi-concave and weakly monotone on the
  nonnegative bundles, and for nonnegative bundles $x \le y$ we have $u^i(x) < u^i(y)$ whenever
  $x_{s\ell} < y_{s\ell}$ for some state $s$ and commodity $\ell$, or $x_{0\ell} < y_{0\ell}$ for
  some perishable commodity $\ell$, one with $F_s(\delta_\ell) = 0$ in every state $s$.

Then the economy has an equilibrium: commodity prices $p$, positive in every coordinate, security
prices $q \ge 0$ and a plan $(x^i, \varphi^i, \psi^i)$ in the budget set of each consumer $i$ at
these prices, such that commodity markets clear,
$\sum_i x^i = \sum_i e^i + \sum_i (0, F(e^i_0))$, security markets clear,
$\sum_i \varphi^i = \sum_i \psi^i$, and no plan in consumer $i$'s budget set gives $u^i$ a higher
value than $x^i$ does.

Source: [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 3,
Theorem 1, p. 454)][geanakoplos2014collateral], whose maintained assumptions also include that the
collateral of each security leaves something at date $1$ in some state, which the source assumes
without loss of generality (Section 2.4, p. 450). -/
public theorem_wanted exists_isCollateralEquilibrium (S L I J : ℕ)
    (hS : 1 ≤ S) (hL : 1 ≤ L) (hI : 1 ≤ I)
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (e : Fin I → CommodityBundle S L)
    (u : Fin I → CommodityBundle S L → ℝ)
    (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ)
    (hFcont : Continuous (fun z : Fin S × (Fin L → ℝ) => F z.1 z.2))
    (hFpos : ∀ s x, 0 ≤ x → 0 ≤ F s x)
    (hAcont : ∀ j, Continuous (A j))
    (hAnn : ∀ j s p, 0 ≤ A j (s, p))
    (hcn : ∀ j, 0 ≤ c j)
    (he : ∀ i, 0 ≤ e i ∧ e i ≠ 0)
    (hagg : ∀ t l, 0 < ((∑ i, e i) +
      survivingGoods F ((∑ i, e i) none)) t l)
    (hucont : ∀ i, ContinuousOn (u i) {x | 0 ≤ x})
    (huqc : ∀ i, QuasiconcaveOn ℝ {x | 0 ≤ x} (u i))
    (humono : ∀ i, MonotoneOn (u i) {x | 0 ≤ x})
    (hustrict : ∀ i x y, 0 ≤ x → x ≤ y →
      ((∃ s l, x (some s) l < y (some s) l) ∨
        (∃ l, isPerishable F l ∧ x none l < y none l)) →
      u i x < u i y) :
    ∃ (p : CommodityPrices S L) (q : SecurityPrices J) (a : Fin I → CollateralPlan S L J),
      (p, q, a) ∈ (economy_with_collateralized_securities S L I J hS hL hI F e u A c hFcont hFpos
        hAcont hAnn hcn he hagg hucont huqc humono hustrict).1.equilibria

end WantedExt.Economics
