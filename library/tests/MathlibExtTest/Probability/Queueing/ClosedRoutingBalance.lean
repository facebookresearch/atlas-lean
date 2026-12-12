/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.ClosedRoutingBalance
import Mathlib.Tactic.FinCases

/-! The closed traffic equations of a two-station network whose stations send every customer to
each other, a periodic routing chain. -/

open Finset

namespace ClosedRoutingBalanceTest

/-- The routing matrix that sends every customer from one of two stations to the other. -/
def swap : StochasticMatrix 1 where
  prob i j := if i = j then 0 else 1
  nonneg i j := by split_ifs <;> norm_num
  row_sum i := by fin_cases i <;> simp [Fin.sum_univ_two]

/-- The swap routing is irreducible, although it has period `2`. -/
theorem swap_isIrreducible : swap.IsIrreducible := by
  intro i j
  by_cases h : i = j
  · refine ⟨2, by norm_num, ?_⟩
    subst h
    fin_cases i <;> simp [StochasticMatrix.matPow, swap, Fin.sum_univ_two]
  · refine ⟨1, by norm_num, ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [StochasticMatrix.matPow, swap]

/-- Equal rates solve the closed traffic equations of the swap routing. -/
theorem traffic_one (i : Fin 2) :
    (fun _ => (1 : ℝ)) i = ∑ j, (fun _ => (1 : ℝ)) j * swap.prob j i := by
  fin_cases i <;> simp [swap, Fin.sum_univ_two]

/-- With the swap routing, every strictly positive solution of the closed traffic equations gives
the two stations equal rates: no aperiodicity is needed. -/
example (Λ : Fin 2 → ℝ) (hΛ : ∀ i, 0 < Λ i) (hsol : ∀ i, Λ i = ∑ j, Λ j * swap.prob j i) :
    Λ 0 = Λ 1 := by
  obtain ⟨c, -, hc⟩ := ((swap.closed_routing_balance).2.2 swap_isIrreducible).2 (fun _ => 1)
    Λ (fun _ => one_pos) traffic_one hΛ hsol
  rw [hc]
  simp

/-- The equal rates `(2, 2)`, divided by their sum, give the stationary distribution
`(1 / 2, 1 / 2)` of the swap routing. -/
example : ∃ π : StochasticMatrix.Distribution 1, swap.IsStationary π ∧ π.val 0 = 1 / 2 := by
  obtain ⟨π, hπ, hval⟩ := (swap.closed_routing_balance).2.1 (fun _ => 2) (fun _ => two_pos)
    (fun i => by fin_cases i <;> simp [swap, Fin.sum_univ_two])
  refine ⟨π, hπ, ?_⟩
  rw [hval]
  simp

end ClosedRoutingBalanceTest
