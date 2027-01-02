/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ProductionEconomyWalrasianEquilibrium
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.List.TFAE
public import MathlibExt.Combinatorics.HPolyhedronRecessionCone

/-!
# Equivalent conditions on production
-/

open scoped Matrix Pointwise

namespace WantedExt.Economics.EquivalentConditionsOnProductionWanted

open WantedExt.Economics.ProductionEconomyWalrasianEquilibriumWanted (ProductionEconomy)
open MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted (recessionCone linealitySpace)

/-- **Equivalent conditions on production.** Let $Y_1, \dots, Y_J \subseteq \mathbb{R}^K$ be the
production sets of a production economy with $J$ producers and $K$ goods; the consumers of the
economy play no role. For a price vector $p \in \mathbb{R}^K$ let

$$
Y_j(p) = \{y \in Y_j : p \cdot y' \le p \cdot y \text{ for every } y' \in Y_j\}
$$

be the set of maximizers of $p \cdot y_j$ over $y_j \in Y_j$, which may be empty. Let
$Y = Y_1 + \dots + Y_J$ be the total production set, the set of the sums $y_1 + \dots + y_J$ with
$y_j \in Y_j$ for every $j$ (so $Y = \{0\}$ when $J = 0$), and let

$$
Y^\infty = \{w \in \mathbb{R}^K : c + \tau w \in Y \text{ for all } c \in Y
  \text{ and } \tau > 0\}
$$

be its recession cone, with $-Y^\infty = \{-w : w \in Y^\infty\}$. In Lean, $Y^\infty$ is
`recessionCone Y` (its definition takes $\tau \ge 0$, which gives the same set) and
$Y^\infty \cap (-Y^\infty)$ is `linealitySpace Y`. For vectors, $p > 0$ means that every
coordinate of $p$ is positive and $p \ge 0$ that every coordinate is nonnegative, and
$\mathbb{R}^K_+ = \{w \in \mathbb{R}^K : w \ge 0\}$. Interiors, closedness and boundedness refer
to the usual topology and metric of $\mathbb{R}^K$.

Jofré, Rockafellar and Wets state that, for production sets $Y_1, \dots, Y_J$ that are each
nonempty, closed and convex, the following conditions are equivalent:

1. there is a price vector $\hat p > 0$ such that $Y_j(\hat p)$ is nonempty and bounded for
   every $j$;
2. the set of $p \ge 0$ such that $Y_j(p)$ is nonempty for every $j$ has nonempty interior;
3. the set of $p \ge 0$ such that $\sup\{p \cdot y_j : y_j \in Y_j\} < \infty$, that is, such
   that $\{p \cdot y_j : y_j \in Y_j\}$ is bounded above, for every $j$ has nonempty interior;
4. $Y$ is closed, $Y^\infty \cap (-Y^\infty) = \{0\}$ and $Y^\infty \cap \mathbb{R}^K_+ = \{0\}$.

Source: [A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
equilibrium* (Section 4, Assumption (A5), the recession cones (4.6), the total production set (4.7),
Proposition 3 with conditions (A5′), (A5′′) and (A5′′′), and its proof through (4.8), pages
40–41)][jofre2007variationalinequalities] (not read; unverified). -/
public theorem_wanted production_conditions_tfae {I J K : ℕ} (E : ProductionEconomy I J K)
    (hne : ∀ j, (E.Y j).Nonempty) (hclosed : ∀ j, IsClosed (E.Y j))
    (hconvex : ∀ j, Convex ℝ (E.Y j)) :
    let maximizers (j : Fin J) (p : Fin K → ℝ) : Set (Fin K → ℝ) :=
      {y ∈ E.Y j | ∀ y' ∈ E.Y j, p ⬝ᵥ y' ≤ p ⬝ᵥ y}
    let Y : Set (Fin K → ℝ) := {y | ∃ x : Fin J → Fin K → ℝ, (∀ j, x j ∈ E.Y j) ∧ ∑ j, x j = y}
    [(∃ p : Fin K → ℝ, (∀ k, 0 < p k) ∧
        ∀ j, (maximizers j p).Nonempty ∧ Bornology.IsBounded (maximizers j p)),
      (interior {p : Fin K → ℝ | 0 ≤ p ∧ ∀ j, (maximizers j p).Nonempty}).Nonempty,
      (interior {p : Fin K → ℝ | 0 ≤ p ∧ ∀ j, BddAbove ((fun y => p ⬝ᵥ y) '' E.Y j)}).Nonempty,
      (IsClosed Y ∧ linealitySpace Y = {0} ∧ recessionCone Y ∩ {w | 0 ≤ w} = {0})].TFAE

end WantedExt.Economics.EquivalentConditionsOnProductionWanted
