/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.WelfareKnapsack
import Mathlib.Tactic

/-!
# Tests for welfare-maximizing knapsack auctions

Two bidders of weight $1$ share the capacity $1$, and the rule serves bidder $0$ when its bid is
above bidder $1$'s and bidder $1$ otherwise, so ties go to bidder $1$.

* The rule maximizes welfare, and a welfare-maximizing rule exists for these unit weights and the
  capacity $1$.
* When bidder $1$ bids $8$, bidder $0$ wins exactly at the bids above $8$, its critical bid is
  $8$, and it pays $8$ at the bid $9$ and $0$ at the bid $8$.
* The auction with critical payments is dominant-strategy incentive compatible.

The rule is explicit, so every hypothesis of the theorems is proved; no hypothesis is assumed.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.WelfareKnapsack

open Finset MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.CriticalBid
  MathlibExt.GameTheory.MechanismDesign.WelfareKnapsack

-- Unit weights.
private def w : Fin 2 → ℝ := fun _ => 1

-- Bidder `0` wins when it bids more than bidder `1`; ties go to bidder `1`.
private noncomputable def S (b : Fin 2 → ℝ) : Finset (Fin 2) := if b 1 < b 0 then {0} else {1}

-- A set of bidders of weight `1` with capacity `1` has at most one element.
private theorem sum_le_of_feasible {T : Finset (Fin 2)} (hT : IsFeasible w 1 T) (b : Fin 2 → ℝ)
    (hb : ∀ j, 0 ≤ b j) : ∑ j ∈ T, b j ≤ max (b 0) (b 1) := by
  have hcard : T.card ≤ 1 := by
    have : ∑ j ∈ T, w j = T.card := by simp [w]
    unfold IsFeasible at hT
    exact_mod_cast this ▸ hT
  rcases Finset.card_le_one_iff_subset_singleton.1 hcard with ⟨a, ha⟩
  rcases Finset.subset_singleton_iff.1 ha with rfl | rfl
  · simp only [sum_empty]
    exact (hb 0).trans (le_max_left _ _)
  · fin_cases a <;> simp

private theorem hS : IsWelfareMaximizer w 1 S := by
  intro b hb
  by_cases h : b 1 < b 0
  · refine ⟨by simp [IsFeasible, S, h, w], fun T hT => ?_⟩
    simp only [S, h, ↓reduceIte, sum_singleton]
    exact (sum_le_of_feasible hT b hb).trans (max_le le_rfl h.le)
  · refine ⟨by simp [IsFeasible, S, h, w], fun T hT => ?_⟩
    simp only [S, h, ↓reduceIte, sum_singleton]
    exact (sum_le_of_feasible hT b hb).trans (max_le (not_lt.1 h) le_rfl)

example : ∃ S, IsWelfareMaximizer w 1 S := exists_isWelfareMaximizer w zero_le_one

-- Bidder `1` bids `8`.
private def b : Fin 2 → ℝ := ![0, 8]

-- Bidder `0` wins exactly at the bids above `8`.
private theorem winningReports_eq : winningReports (served S) 0 b = Set.Ioi 8 := by
  ext z
  simp only [winningReports, served, S, b, Set.mem_ofPred_eq, Set.mem_Ioi]
  by_cases hz : 8 < z
  · simp [hz, (show (0 : ℝ) ≤ 8 by norm_num).trans hz.le]
  · simp [hz]

example : cutoff (winningReports (served S) 0 b) = 8 := by
  rw [winningReports_eq, cutoff, csInf_Ioi]

-- At the bid `9` bidder `0` pays `8`, at the bid `8` it pays nothing.
example : payment (winningReports (served S) 0 b) 9 = 8 ∧
    payment (winningReports (served S) 0 b) 8 = 0 := by
  rw [winningReports_eq]
  constructor
  · simp [payment, cutoff, csInf_Ioi, show (8 : ℝ) < 9 by norm_num]
  · simp [payment]

-- The auction with critical payments is dominant-strategy incentive compatible.
example : DSIC (fun b i => if served S b i then 1 else 0)
    (fun b i => payment (winningReports (served S) i b) (b i)) :=
  (truthful hS).1

end MathlibExtTest.GameTheory.MechanismDesign.WelfareKnapsack
