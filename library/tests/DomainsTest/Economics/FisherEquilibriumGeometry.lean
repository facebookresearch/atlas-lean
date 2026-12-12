/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FisherEquilibriumGeometry

/-! # Tests for the geometry of Fisher equilibria

A tied two-buyer, two-good market: budgets `1` and `3`, every buyer values every good at `1`.
Its equilibrium prices are `(2, 2)` and its equilibrium utilities `(1/2, 3/2)`, but the
equilibrium (equivalently, Eisenberg–Gale optimal) allocation is not unique: the two
allocations `xA` and `xB` below differ, and so does every point of the segment between them.
-/

open MathlibExt.Economics Matrix

namespace FisherEquilibriumGeometryTest

/-- Two buyers with budgets `1` and `3`, two goods, every utility `1`. -/
noncomputable def tiedMarket : LinearFisherMarket (Fin 2) (Fin 2) where
  budget := ![1, 3]
  utility := fun _ _ => 1
  budget_pos := by intro i; fin_cases i <;> norm_num
  utility_nonneg := by intro i j; norm_num
  exists_valued_good := by intro i; exact ⟨0, one_pos⟩
  exists_valuing_buyer := by intro j; exact ⟨0, one_pos⟩

/-- The equilibrium prices. -/
noncomputable def p₀ : Fin 2 → ℝ := ![2, 2]

/-- Buyer `0` gets half of good `0`; buyer `1` gets the other half and all of good `1`. -/
noncomputable def xA : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 0], ![1 / 2, 1]]

/-- Buyer `0` gets half of good `1`; buyer `1` gets all of good `0` and the other half. -/
noncomputable def xB : Fin 2 → Fin 2 → ℝ := ![![0, 1 / 2], ![1, 1 / 2]]

/-- A feasible allocation with positive utilities `(1/2, 1)` that leaves half of good `1`
unsold. -/
noncomputable def xBad : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 0], ![1 / 2, 1 / 2]]

theorem isEquilibrium_xA : tiedMarket.IsEquilibrium p₀ xA := by
  rw [LinearFisherMarket.isEquilibrium_iff_satisfiesEquilibriumConditions]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [p₀]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [xA]
  · intro j; fin_cases j <;> norm_num [xA, Fin.sum_univ_two]
  · intro j _; fin_cases j <;> norm_num [xA, Fin.sum_univ_two]
  · intro i j _ k; fin_cases j <;> fin_cases k <;> norm_num [tiedMarket, p₀]
  · intro i; fin_cases i <;> norm_num [tiedMarket, p₀, xA, dotProduct, Fin.sum_univ_two]

theorem isEquilibrium_xB : tiedMarket.IsEquilibrium p₀ xB := by
  rw [LinearFisherMarket.isEquilibrium_iff_satisfiesEquilibriumConditions]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [p₀]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [xB]
  · intro j; fin_cases j <;> norm_num [xB, Fin.sum_univ_two]
  · intro j _; fin_cases j <;> norm_num [xB, Fin.sum_univ_two]
  · intro i j _ k; fin_cases j <;> fin_cases k <;> norm_num [tiedMarket, p₀]
  · intro i; fin_cases i <;> norm_num [tiedMarket, p₀, xB, dotProduct, Fin.sum_univ_two]

theorem isEisenbergGaleOptimal_xA : tiedMarket.IsEisenbergGaleOptimal xA :=
  isEquilibrium_xA.isEisenbergGaleOptimal

theorem isEisenbergGaleOptimal_xB : tiedMarket.IsEisenbergGaleOptimal xB :=
  isEquilibrium_xB.isEisenbergGaleOptimal

/-- The two optimal allocations are different. -/
theorem xA_ne_xB : xA ≠ xB := by
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num [xA, xB] at this

/-- Optimal allocations are not unique in this market. -/
theorem not_optimal_allocation_unique :
    ¬ ∀ x y, tiedMarket.IsEisenbergGaleOptimal x → tiedMarket.IsEisenbergGaleOptimal y →
      x = y :=
  fun h => xA_ne_xB (h _ _ isEisenbergGaleOptimal_xA isEisenbergGaleOptimal_xB)

/-- Yet they give the same utilities, which the library proves without computing them. -/
example (i : Fin 2) : tiedMarket.utility i ⬝ᵥ xA i = tiedMarket.utility i ⬝ᵥ xB i :=
  isEisenbergGaleOptimal_xA.utility_eq isEisenbergGaleOptimal_xB i

/-- The optimal utility vector, computed. -/
theorem utility_xA : ∀ i, tiedMarket.utility i ⬝ᵥ xA i = ![1 / 2, 3 / 2] i := by
  intro i; fin_cases i <;> norm_num [tiedMarket, xA, dotProduct, Fin.sum_univ_two]

/-- Every optimal allocation gives the utilities `(1/2, 3/2)`. -/
theorem utility_of_isEisenbergGaleOptimal {x : Fin 2 → Fin 2 → ℝ}
    (hx : tiedMarket.IsEisenbergGaleOptimal x) (i : Fin 2) :
    tiedMarket.utility i ⬝ᵥ x i = ![1 / 2, 3 / 2] i := by
  rw [hx.utility_eq isEisenbergGaleOptimal_xA i, utility_xA]

/-- The midpoint of `xA` and `xB` is optimal (convexity), and differs from both. -/
theorem isEisenbergGaleOptimal_midpoint :
    tiedMarket.IsEisenbergGaleOptimal ((1 / 2 : ℝ) • xA + (1 / 2 : ℝ) • xB) :=
  LinearFisherMarket.convex_setOf_isEisenbergGaleOptimal isEisenbergGaleOptimal_xA
    isEisenbergGaleOptimal_xB (by norm_num) (by norm_num) (by norm_num)

example : (1 / 2 : ℝ) • xA + (1 / 2 : ℝ) • xB ≠ xA := by
  intro h
  have := congrFun (congrFun h 1) 0
  norm_num [xA, xB] at this

/-- The midpoint is an equilibrium allocation at the same prices `p₀`. -/
example : tiedMarket.IsEquilibrium p₀ ((1 / 2 : ℝ) • xA + (1 / 2 : ℝ) • xB) :=
  isEisenbergGaleOptimal_midpoint.isEquilibrium isEquilibrium_xA

/-- Every point of the segment from `xA` to `xB` is an equilibrium allocation at `p₀`. -/
example (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tiedMarket.IsEquilibrium p₀ (t • xA + (1 - t) • xB) :=
  LinearFisherMarket.convex_setOf_isEquilibrium p₀ isEquilibrium_xA isEquilibrium_xB ht0
    (by linarith) (by ring)

/-- The equilibrium allocations, with whatever prices, form a convex set containing `xA` and
`xB`. -/
example : ∃ p, tiedMarket.IsEquilibrium p ((1 / 3 : ℝ) • xA + (2 / 3 : ℝ) • xB) :=
  LinearFisherMarket.convex_setOf_exists_isEquilibrium ⟨p₀, isEquilibrium_xA⟩
    ⟨p₀, isEquilibrium_xB⟩ (by norm_num) (by norm_num) (by norm_num)

/-- **Unique prices.** Every equilibrium of the market, whatever its allocation, has prices
`(2, 2)`. -/
theorem price_of_isEquilibrium {q : Fin 2 → ℝ} {y : Fin 2 → Fin 2 → ℝ}
    (h : tiedMarket.IsEquilibrium q y) : q = p₀ :=
  h.price_eq isEquilibrium_xA

/-- The price of good `0`, read off from allocation `xB`: `budget 1 * 1 / (3/2) = 2`, attained by
buyer `1`, who receives good `0`. -/
example : tiedMarket.budget 1 * tiedMarket.utility 1 0 / (tiedMarket.utility 1 ⬝ᵥ xB 1) = p₀ 0 :=
  isEquilibrium_xB.price_ratio_le.2 1 0 (by norm_num [xB])

example (j : Fin 2) :
    IsGreatest (Set.range fun i =>
      tiedMarket.budget i * tiedMarket.utility i j / (tiedMarket.utility i ⬝ᵥ xA i)) 2 := by
  have h := isEquilibrium_xA.isGreatest_price j
  fin_cases j <;> simpa [p₀] using h

/-- Rescaled prices `(4, 4)` support no allocation: a Fisher budget is nominal. -/
example (x : Fin 2 → Fin 2 → ℝ) : ¬ tiedMarket.IsEquilibrium ![4, 4] x := by
  intro h
  have := congrFun (h.price_eq isEquilibrium_xA) 0
  norm_num [p₀] at this

/-- Unequal prices support no allocation either. -/
example (x : Fin 2 → Fin 2 → ℝ) : ¬ tiedMarket.IsEquilibrium ![1, 3] x := by
  intro h
  have := congrFun (h.price_eq isEquilibrium_xA) 0
  norm_num [p₀] at this

/-- A feasible allocation with positive utilities that is not optimal: buyer `1` gets `1`, not
`3/2`. -/
theorem not_isEisenbergGaleOptimal_xBad : ¬ tiedMarket.IsEisenbergGaleOptimal xBad := by
  intro h
  have := utility_of_isEisenbergGaleOptimal h 1
  norm_num [tiedMarket, xBad, dotProduct, Fin.sum_univ_two] at this

theorem isFeasible_xBad : LinearFisherMarket.IsFeasible xBad ∧
    ∀ i, 0 < tiedMarket.utility i ⬝ᵥ xBad i := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [xBad]
  · intro j; fin_cases j <;> norm_num [xBad, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [tiedMarket, xBad, dotProduct, Fin.sum_univ_two]

/-- Swapping the buyers' utilities, `(3/2, 1/2)`, is feasible but not optimal: the utility
vector, not just its multiset of values, is unique. -/
example : ¬ tiedMarket.IsEisenbergGaleOptimal ![![1, 1 / 2], ![0, 1 / 2]] := by
  intro h
  have := utility_of_isEisenbergGaleOptimal h 0
  norm_num [tiedMarket, dotProduct, Fin.sum_univ_two] at this

/-- Strict concavity at the midpoint of `xA` and `xBad`, whose utilities differ for buyer `1`. -/
example : (tiedMarket.eisenbergGaleObjective xA + tiedMarket.eisenbergGaleObjective xBad) / 2 <
    tiedMarket.eisenbergGaleObjective ((1 / 2 : ℝ) • xA + (1 / 2 : ℝ) • xBad) :=
  LinearFisherMarket.eisenbergGaleObjective_midpoint_gt isEisenbergGaleOptimal_xA.2.1
    isFeasible_xBad.2 ⟨1, by norm_num [tiedMarket, xA, xBad, dotProduct, Fin.sum_univ_two]⟩

end FisherEquilibriumGeometryTest
