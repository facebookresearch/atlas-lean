/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FirstWelfare
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Date-event contingent-commodity exchange economies

A contingent-commodity exchange economy indexes each physical good by its date-event node, so
uncertainty enters through a finite-dimensional Arrow–Debreu commodity space. Let $S$ be a finite
nonempty set of date-1 states of nature and $L \ge 1$ the number of physical goods per node. The
date-event nodes $\mathcal N$ are date $0$ together with the states, $\{0\} \cup S$, or the states
alone, $S$, for a one-period economy. An economy is a pure exchange economy on the
$L |\mathcal N|$ contingent commodities, with a finite nonempty set of consumers, nonnegative
endowments and a strictly positive aggregate endowment.

## Main declarations

* `ContingentCommodityEconomy I S L dateZero`: a pure exchange economy (`ExchangeEconomy`) on the
  contingent commodities `Fin L × cond dateZero (Option S) S`, where `none : Option S` is node
  `0`, with nonempty `I`, finite nonempty `S`, `1 ≤ L`, nonnegative endowments and a strictly
  positive aggregate endowment.
* `finrank_contingentCommodities`: the contingent commodity space has dimension `L * (|S| + 1)`
  with a date-0 good and `L * |S|` without one.
-/

public section

namespace MathlibExt.Economics

-- Utilities stay total, as in the pure exchange economy extended here; only their restriction
-- to the nonnegative orthant (the page's consumption set) matters.
/-- **Date-event contingent-commodity exchange economy.** Let $I$ be a finite nonempty set of
consumers, let $L \ge 1$ be the number of physical commodities per date-event node, and let $S$
be a finite nonempty set of date-1 states of nature. The set of date-event nodes $\mathcal N$ is
$\{0\} \cup S$, with node $0$ an added node denoting date $0$, or $S$ alone, for a one-period
economy with no date-0 good. A contingent commodity is a pair of a physical commodity
$\ell \in \{0, 1, \ldots, L - 1\}$ and a node $n \in \mathcal N$, so the contingent commodity
space is $\mathbb{R}^{L |\mathcal N|}$, and the consumption set of every consumer $i \in I$ is the
nonnegative orthant $X_i = \mathbb{R}_+^{L |\mathcal N|}$.

The economy is a pure exchange economy on the contingent commodities. Each consumer $i \in I$ is
endowed with a contingent bundle $\omega_i = (\omega_{i,n})_{n \in \mathcal N} \in X_i$, with
aggregate endowment $\sum_{i \in I} \omega_i \gg 0$, that is, strictly positive in every contingent
commodity, and has a utility function $U_i$ over state-contingent consumption plans
$x_i = (x_{i,n})_{n \in \mathcal N}$. Each $U_i$ is given on all of $\mathbb{R}^{L |\mathcal N|}$,
and only its restriction $U_i : X_i \to \mathbb{R}$ to the consumption set matters.

Source: as defined on the repository page [Date-event contingent-commodity exchange
economy](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/general-equilibrium/uncertainty-and-incomplete-markets/arrow-debreu-contingent-claims/date-event-tree-and-contingent-commodities.md),
which credits [Gerard Debreu, *Theory of Value: An Axiomatic Analysis of Economic Equilibrium*
(Chapter 7, Sections 7.1–7.6 (pp. 98–102))][debreu1959theory] (not read; unverified) and
[Kenneth J. Arrow, *The Role of Securities in the Optimal Allocation of Risk-bearing* (Section 1
(pp. 91–93))][arrow1964role] (not read; unverified). -/
structure ContingentCommodityEconomy (I S : Type*) [Fintype I] (L : ℕ) (dateZero : Bool) extends
    ExchangeEconomy I (Fin L × cond dateZero (Option S) S) where
  /-- The set $I$ of consumers is nonempty. -/
  nonempty_consumers : Nonempty I
  /-- The set $S$ of date-1 states of nature is finite. -/
  finite_states : Finite S
  /-- The set $S$ of date-1 states of nature is nonempty. -/
  nonempty_states : Nonempty S
  /-- There is at least one physical commodity per date-event node: $L \ge 1$. -/
  one_le_goods : 1 ≤ L
  /-- Every endowment $\omega_i$ lies in the consumption set: all its entries are nonnegative. -/
  endowment_nonneg : ∀ i, 0 ≤ endowment i
  /-- The aggregate endowment $\sum_{i \in I} \omega_i$ is strictly positive in every contingent
  commodity. -/
  aggregate_endowment_pos : ∀ c, 0 < ∑ i, endowment i c

/-- **Dimension of the contingent commodity space.** Let $L$ be a natural number, let $S$ be a
finite set of date-1 states of nature, and let $\mathcal N$ be the set of date-event nodes, either
$\{0\} \cup S$, with an added node $0$ for date $0$, or $S$ alone. The contingent commodity space
$\mathbb{R}^{L |\mathcal N|}$ has dimension $L (|S| + 1)$ in the first case and dimension $L |S|$
in the second.

Source: derived here. -/
theorem finrank_contingentCommodities (S : Type*) [Fintype S] (L : ℕ) (dateZero : Bool) :
    Module.finrank ℝ (Fin L × cond dateZero (Option S) S → ℝ) =
      L * (Fintype.card S + cond dateZero 1 0) := by
  cases dateZero
  · change Module.finrank ℝ (Fin L × S → ℝ) = _
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
    rfl
  · change Module.finrank ℝ (Fin L × Option S → ℝ) = _
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option]
    rfl

end MathlibExt.Economics
