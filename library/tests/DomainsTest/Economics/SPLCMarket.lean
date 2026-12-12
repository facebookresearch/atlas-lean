/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.SPLCMarket
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for markets with separable piecewise-linear concave utilities

* A function with one bounded segment of slope `2` and length `1`, then slope `1`.
* A Fisher market with two agents and two goods: agent `0` has a bounded segment of slope `2` and
  length `1/2` for good `0`, after which good `0` is worth nothing to her, and slope `1` for good
  `1`; agent `1` has slope `1` for both goods; the budgets are `1` and `1`. The prices `(1, 1)` are
  equilibrium prices, with the allocation `x 0 = (1/2, 1/2)`, `x 1 = (1/2, 1/2)`. At the prices
  `(0, 1)` agent `1` has no utility-maximizing affordable bundle, so they are not equilibrium
  prices.
* An Arrow–Debreu market with two agents and two goods: agent `i` owns good `i` and values only
  the other good, at slope `1`; the prices `(1, 1)` are equilibrium prices, each agent receiving
  the other good, and so are `(2, 2)`.
* The size of the Fisher market: `0` takes `2` bits, `1` takes `3`, and `2` and `1/2` take `4`, so
  the market takes `25`.
-/

namespace MathlibExt.Economics.SPLCMarketTest

open MathlibExt.Economics Matrix

/-! ### Piecewise-linear concave utility functions -/

-- The function with the segments `l` and the last slope `c`, `l` and `c` subject to the
-- conditions of `PLCUtility`.
private def linear (c : ℚ) (hc : 0 ≤ c) : PLCUtility where
  segments := []
  lastSlope := c
  length_pos := by simp
  slope_antitone := by simp
  lastSlope_nonneg := hc

-- One bounded segment of slope `2` and length `1`, then slope `1`.
private def kinked : PLCUtility where
  segments := [(2, 1)]
  lastSlope := 1
  length_pos := by simp
  slope_antitone := by simp
  lastSlope_nonneg := by norm_num

example : kinked.eval 3 = 4 := by
  norm_num [kinked, PLCUtility.eval, PLCUtility.evalSegments]

example : kinked.eval (1 / 2) = 1 := by
  norm_num [kinked, PLCUtility.eval, PLCUtility.evalSegments]

-- One bounded segment of slope `2` and length `1/2`, then nothing more.
private def capped : PLCUtility where
  segments := [(2, 1 / 2)]
  lastSlope := 0
  length_pos := by simp
  slope_antitone := by simp
  lastSlope_nonneg := le_rfl

private theorem eval_linear (c : ℚ) (hc : 0 ≤ c) {y : ℝ} (hy : 0 ≤ y) :
    (linear c hc).eval y = c * y := by
  simp [linear, PLCUtility.eval, PLCUtility.evalSegments, max_eq_left hy]

private theorem eval_capped {y : ℝ} (hy : 0 ≤ y) : capped.eval y = 2 * min y (1 / 2) := by
  simp only [capped, PLCUtility.eval, PLCUtility.evalSegments, max_eq_left hy]
  push_cast
  ring

/-! ### A Fisher market -/

private def fisher : SPLCMarket (Fin 2) (Fin 2) where
  utility i j := if i = 0 then (if j = 0 then capped else linear 1 zero_le_one)
    else linear 1 zero_le_one
  means := Sum.inl fun _ => 1
  means_valid := fun _ => zero_le_one

private theorem utilityOf_fisher_zero {y : Fin 2 → ℝ} (hy : 0 ≤ y) :
    fisher.utilityOf 0 y = 2 * min (y 0) (1 / 2) + y 1 := by
  simp [SPLCMarket.utilityOf, fisher, Fin.sum_univ_two, eval_capped (hy 0),
    eval_linear 1 zero_le_one (hy 1)]

private theorem utilityOf_fisher_one {y : Fin 2 → ℝ} (hy : 0 ≤ y) :
    fisher.utilityOf 1 y = y 0 + y 1 := by
  simp [SPLCMarket.utilityOf, fisher, Fin.sum_univ_two, eval_linear 1 zero_le_one (hy 0),
    eval_linear 1 zero_le_one (hy 1)]

private theorem budget_fisher (p : Fin 2 → ℝ) (i : Fin 2) : fisher.budget p i = 1 := by
  simp [SPLCMarket.budget, fisher]

-- The prices `(1, 1)` are equilibrium prices, each agent receiving half of each good.
example : fisher.IsEquilibriumPrices fun _ => 1 := by
  refine ⟨fun _ => zero_le_one, fun _ _ => 1 / 2, fun i => ?_, fun j => ?_⟩
  · have hx : (0 : Fin 2 → ℝ) ≤ fun _ => 1 / 2 := fun _ => by norm_num
    refine ⟨⟨hx, ?_⟩, fun y ⟨hy, hcost⟩ => ?_⟩
    · rw [budget_fisher]
      simp [dotProduct]
    · rw [budget_fisher] at hcost
      simp only [dotProduct, Fin.sum_univ_two, one_mul] at hcost
      have h0 : 0 ≤ y 0 := hy 0
      have h1 : 0 ≤ y 1 := hy 1
      fin_cases i
      · simp only [Fin.zero_eta]
        rw [utilityOf_fisher_zero hy, utilityOf_fisher_zero hx]
        have := min_le_right (y 0) (1 / 2)
        have := min_le_left (y 0) (1 / 2)
        norm_num
        linarith
      · simp only [Fin.mk_one]
        rw [utilityOf_fisher_one hy, utilityOf_fisher_one hx]
        norm_num
        linarith
  · simp

-- At the prices `(0, 1)` agent `1` has no utility-maximizing affordable bundle: adding a unit of
-- the free good `0` to any affordable bundle keeps it affordable and raises her utility.
example : ¬ fisher.IsEquilibriumPrices ![0, 1] := by
  rintro ⟨-, x, hdem, -⟩
  obtain ⟨⟨hx, hcost⟩, hmax⟩ := hdem 1
  set y : Fin 2 → ℝ := fun j => x 1 j + if j = 0 then 1 else 0 with hydef
  have hy : 0 ≤ y := fun j => by
    have := hx j
    simp only [hydef]
    split_ifs <;> linarith
  have hycost : ![(0 : ℝ), 1] ⬝ᵥ y = ![(0 : ℝ), 1] ⬝ᵥ x 1 := by
    simp [dotProduct, Fin.sum_univ_two, hydef]
  have := hmax y ⟨hy, hycost ▸ hcost⟩
  rw [utilityOf_fisher_one hy, utilityOf_fisher_one hx] at this
  simp [hydef] at this
  linarith

-- The size of the Fisher market: `0` takes `2` bits, `1` takes `3`, and `2` and `1/2` take `4`.
private theorem size_two : Nat.size 2 = 2 := by
  simpa using Nat.size_pow (n := 1)

example : fisher.size = 25 := by
  have hsign : Int.sign 2 = 1 := rfl
  simp [SPLCMarket.size, fisher, capped, linear, PLCUtility.size, PLCUtility.ratSize,
    Fin.sum_univ_two, size_two, hsign]

/-! ### An Arrow–Debreu market -/

-- Agent `i` owns good `i` and values only the other good.
private def swap : SPLCMarket (Fin 2) (Fin 2) where
  utility i j := if i = j then linear 0 le_rfl else linear 1 zero_le_one
  means := Sum.inr fun i j => if i = j then 1 else 0
  means_valid := by
    refine ⟨fun i j => by dsimp only; split_ifs <;> norm_num, fun j => ?_⟩
    fin_cases j <;> simp

private theorem utilityOf_swap (i : Fin 2) {y : Fin 2 → ℝ} (hy : 0 ≤ y) :
    swap.utilityOf i y = if i = 0 then y 1 else y 0 := by
  fin_cases i <;>
    simp [SPLCMarket.utilityOf, swap, Fin.sum_univ_two, eval_linear 0 le_rfl (hy 0),
      eval_linear 0 le_rfl (hy 1), eval_linear 1 zero_le_one (hy 0),
      eval_linear 1 zero_le_one (hy 1)]

-- With equal prices `c > 0` each agent sells her good and buys the other one.
private theorem isEquilibriumPrices_swap {c : ℝ} (hc : 0 < c) :
    swap.IsEquilibriumPrices fun _ => c := by
  refine ⟨fun _ => hc.le, fun i j => if i = j then 0 else 1, fun i => ?_, fun j => ?_⟩
  · have hx : (0 : Fin 2 → ℝ) ≤ fun j => if i = j then 0 else 1 := fun j => by
      simp only [Pi.zero_apply]
      split_ifs <;> norm_num
    have hbudget : swap.budget (fun _ => c) i = c := by
      fin_cases i <;> simp [SPLCMarket.budget, swap, dotProduct, Fin.sum_univ_two]
    refine ⟨⟨hx, ?_⟩, fun y ⟨hy, hcost⟩ => ?_⟩
    · rw [hbudget]
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
    · rw [hbudget] at hcost
      simp only [dotProduct, Fin.sum_univ_two] at hcost
      have h0 : 0 ≤ y 0 := hy 0
      have h1 : 0 ≤ y 1 := hy 1
      rw [utilityOf_swap i hy, utilityOf_swap i hx]
      fin_cases i
      · simp only [Fin.zero_eta, ite_true]
        norm_num
        nlinarith
      · simp only [Fin.mk_one]
        norm_num
        nlinarith
  · fin_cases j <;> simp [Fin.sum_univ_two]

example : swap.IsEquilibriumPrices fun _ => 1 := isEquilibriumPrices_swap one_pos

example : swap.IsEquilibriumPrices fun _ => 2 := isEquilibriumPrices_swap two_pos

end MathlibExt.Economics.SPLCMarketTest
