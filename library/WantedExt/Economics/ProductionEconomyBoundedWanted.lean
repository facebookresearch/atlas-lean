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
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Economics.ProductionEconomyBoundedWanted

open ProductionEconomyWalrasianEquilibriumWanted

/-- **The production economy is bounded.** Jofré, Rockafellar and Wets state that, for a production
economy with `I > 0` consumers, `J` producers and `K` goods, the set of feasible allocations is
bounded under the following conditions. Each consumption set is nonempty, closed and convex and
lies in the nonnegative orthant, and each production set is nonempty, closed and convex. There is
a price vector `p` with every coordinate strictly positive such that, for each producer `j`, the
set of profit maximizers of `p ⬝ᵥ y` over `E.Y j` is nonempty and bounded.

Source: [A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
equilibrium* (Section 4, Assumptions (A1), (A4) and (A5), p. 40; Section 5, Theorem 2,
p. 42)][jofre2007variationalinequalities] (not read; unverified). -/
public theorem_wanted isBounded_of_boundedProfitMaximizers {I J K : ℕ}
    (E : ProductionEconomy I J K)
    (hX : ∀ i, (E.X i).Nonempty ∧ IsClosed (E.X i) ∧ Convex ℝ (E.X i) ∧ E.X i ⊆ Set.Ici 0)
    (hY : ∀ j, (E.Y j).Nonempty ∧ IsClosed (E.Y j) ∧ Convex ℝ (E.Y j))
    (hPrice : ∃ p : Fin K → ℝ, (∀ k, 0 < p k) ∧ ∀ j,
      let maximizers : Set (Fin K → ℝ) := {y ∈ E.Y j | IsMaxOn (fun w => p ⬝ᵥ w) (E.Y j) y}
      maximizers.Nonempty ∧ Bornology.IsBounded maximizers) :
    (walrasianEquilibriumSpecification I J K E).IsBounded

end WantedExt.Economics.ProductionEconomyBoundedWanted
