/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ProductionEconomyWalrasianEquilibrium
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Strict feasibility of a production economy

Strong survivability implies strict feasibility when each producer's production set is convex.
-/

namespace Domains.Economics.ProductionEconomyStrictFeasibility

open scoped BigOperators
open WantedExt.Economics.ProductionEconomyWalrasianEquilibriumWanted

/-- In a production economy with `I > 0` consumers, `J` producers and `K` goods, the economy is
strictly feasible if every production set `E.Y j` is convex and strong survivability holds:
each consumer `i` has a bundle `x ∈ E.X i` and vectors `y j ∈ E.Y j` such that every coordinate
of `x` is strictly below the corresponding coordinate of `E.e i + ∑ j, E.θ i j • y j`.
The shares `E.θ i j` are nonnegative and sum to one over consumers for each producer, as part
of the production economy. Strict feasibility means that some consumption and production
vectors in their respective sets have negative excess demand (total consumption minus total
production minus total endowment) in every coordinate.

Source: [A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
 equilibrium* (§4, Assumption (A6), p. 40;
 §5, Proposition 4, p. 42)][jofre2007variationalinequalities] (not read; unverified). -/
public theorem strictlyFeasible_of_strongSurvivability {I J K : ℕ} (E : ProductionEconomy I J K)
    (hconv : ∀ j, Convex ℝ (E.Y j))
    (hsurvive : ∀ i, ∃ (x : Fin K → ℝ) (y : Fin J → Fin K → ℝ),
      x ∈ E.X i ∧ (∀ j, y j ∈ E.Y j) ∧
        ∀ k, x k < (E.e i + ∑ j, E.θ i j • y j) k) :
    (walrasianEquilibriumSpecification I J K E).IsStrictlyFeasible := by
  choose x yShare hx hy hbudget using hsurvive
  let y (j : Fin J) : Fin K → ℝ := ∑ i, E.θ i j • yShare i j
  have hy_mem (j : Fin J) : y j ∈ E.Y j :=
    (hconv j).sum_mem (fun i _ => E.θ_nonneg i j) (E.θ_sum j) (fun i _ => hy i j)
  refine (walrasianEquilibriumSpecification I J K E).strictlyFeasible_iff.mpr
    ⟨x, y, hx, hy_mem, ?_⟩
  have hresources : (∑ i, (E.e i + ∑ j, E.θ i j • yShare i j)) =
      (∑ i, E.e i) + ∑ j, y j := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hconsumers : (Finset.univ : Finset (Fin I)).Nonempty :=
    ⟨⟨0, E.consumer_pos⟩, Finset.mem_univ _⟩
  intro k
  have hlt : (∑ i, x i) k < (∑ i, (E.e i + ∑ j, E.θ i j • yShare i j)) k := by
    simpa only [Finset.sum_apply] using
      Finset.sum_lt_sum_of_nonempty hconsumers (fun i _ => hbudget i k)
  rw [hresources, Pi.add_apply] at hlt
  simpa only [excessDemand, Pi.sub_apply] using sub_neg.mpr (sub_right_lt_of_lt_add hlt)

end Domains.Economics.ProductionEconomyStrictFeasibility
