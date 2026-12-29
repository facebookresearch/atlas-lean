/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Networking.RateAllocation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Proportional fairness and Pareto efficiency of rate allocations -/

@[expose] public section

namespace Cslib.Algorithms.Networking.RateNetwork

variable {L S : ℕ} (N : RateNetwork L S)

/-- A feasible rate vector is Pareto-efficient if increasing any coordinate in another
feasible vector forces some coordinate to decrease. A Pareto-efficient allocation need
not have positive rates.

Source: J.-Y. Le Boudec, [*Rate adaptation, congestion control and fairness: a tutorial*](https://leboudec.github.io/leboudec/latex/cc/LEB3132.pdf), EPFL, 1 November 2021, §1.1.2, Definition 1.1.1. -/
def IsParetoEfficient (x : Fin S → ℝ) : Prop :=
  x ∈ N.feasible ∧
    ∀ y ∈ N.feasible, ∀ i, x i < y i → ∃ j, y j < x j

/-- A feasible rate vector is proportionally fair if every one of its rates is positive
and the sum of relative changes to any feasible vector is nonpositive. The competing vector
may have zero rates. Each relative change is measured against the original rate.

Source: J.-Y. Le Boudec, [*Rate adaptation, congestion control and fairness: a tutorial*](https://leboudec.github.io/leboudec/latex/cc/LEB3132.pdf), EPFL, 1 November 2021, §1.2.2, Definition 1.2.3. -/
def IsProportionallyFair (x : Fin S → ℝ) : Prop :=
  x ∈ N.feasible ∧ (∀ i, 0 < x i) ∧
    ∀ y ∈ N.feasible, ∑ i, (y i - x i) / x i ≤ 0

/-- **Proportionally fair allocations are Pareto-efficient.** If no rate decreases and
one rate strictly increases, the sum of proportional changes is strictly positive.

Source: J.-Y. Le Boudec, [*Rate adaptation, congestion control and fairness: a tutorial*](https://leboudec.github.io/leboudec/latex/cc/LEB3132.pdf), EPFL, 1 November 2021, §1.2.2, Theorem 1.2.5. -/
theorem isParetoEfficient_of_isProportionallyFair {x : Fin S → ℝ}
    (hx : N.IsProportionallyFair x) : N.IsParetoEfficient x := by
  classical
  refine ⟨hx.1, fun y hy i hi => ?_⟩
  by_contra h
  have hle (j : Fin S) : x j ≤ y j := le_of_not_gt (fun hj => h ⟨j, hj⟩)
  have hpos : 0 < ∑ j, (y j - x j) / x j :=
    Finset.sum_pos' (fun j _ => div_nonneg (sub_nonneg.mpr (hle j)) (hx.2.1 j).le)
      ⟨i, Finset.mem_univ i, div_pos (sub_pos.mpr hi) (hx.2.1 i)⟩
  exact (not_lt_of_ge (hx.2.2 y hy)) hpos

/-- A feasible vector is Pareto-efficient if each source uses some saturated link.
The link can differ from source to source; unused links need not be saturated.

Source: J.-Y. Le Boudec, [*Rate adaptation, congestion control and fairness: a tutorial*](https://leboudec.github.io/leboudec/latex/cc/LEB3132.pdf), EPFL, 1 November 2021, §1.1.2, Definition 1.1.1 and the example following it.

The sufficient condition is derived here for arbitrary nonnegative routing weights. -/
theorem isParetoEfficient_of_saturated_routes {x : Fin S → ℝ} (hx : x ∈ N.feasible)
    (hsat : ∀ i, ∃ l ∈ N.route i, N.Saturated x l) : N.IsParetoEfficient x := by
  classical
  refine ⟨hx, fun y hy i hi => ?_⟩
  by_contra h
  have hle (j : Fin S) : x j ≤ y j := le_of_not_gt (fun hj => h ⟨j, hj⟩)
  obtain ⟨l, hl, he⟩ := hsat i
  have hlt : (∑ j, N.routing l j * x j) < ∑ j, N.routing l j * y j :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (N.routing_nonneg l j))
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (N.mem_route_iff.mp hl)⟩
  rw [N.saturated_iff.mp he] at hlt
  exact (not_lt_of_ge ((N.mem_feasible_iff.mp hy).2 l)) hlt

end Cslib.Algorithms.Networking.RateNetwork
