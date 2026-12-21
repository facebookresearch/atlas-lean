/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FacilityCostShapley
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.ApproximateCore
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.FacilityCostShapley

/-! ### The cost table and the Shapley cost shares -/

private theorem cost_coe (S : Finset (Fin 3)) :
    facilityCost.charFun ↑S = (facilityCostNat S : ℝ) := by
  classical
  have h : univ.filter (· ∈ (S : Set (Fin 3))) = S := by ext i; simp
  simp only [facilityCost]
  congr 1
  convert congrArg facilityCostNat h

private theorem facilityCost_table :
    facilityCost.charFun ↑({0} : Finset (Fin 3)) = 4 ∧
    facilityCost.charFun ↑({1} : Finset (Fin 3)) = 3 ∧
    facilityCost.charFun ↑({2} : Finset (Fin 3)) = 3 ∧
    facilityCost.charFun ↑({0, 1} : Finset (Fin 3)) = 6 ∧
    facilityCost.charFun ↑({1, 2} : Finset (Fin 3)) = 4 ∧
    facilityCost.charFun ↑({0, 2} : Finset (Fin 3)) = 7 ∧
    facilityCost.charFun Set.univ = 8 := by
  simp only [← coe_univ, cost_coe]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_cast

private abbrev Order3 := Fin (Fintype.card (Fin 3)) ≃ Fin 3
private def abc : Order3 := finCongr (Fintype.card_fin 3)
private def acb : Order3 := abc.trans (Equiv.swap 1 2)
private def bac : Order3 := abc.trans (Equiv.swap 0 1)
private def bca : Order3 := bac.trans (Equiv.swap 0 2)
private def cab : Order3 := acb.trans (Equiv.swap 0 2)
private def cba : Order3 := abc.trans (Equiv.swap 0 2)

example : List.ofFn abc = [0, 1, 2] ∧ List.ofFn acb = [0, 2, 1] ∧
    List.ofFn bac = [1, 0, 2] ∧ List.ofFn bca = [1, 2, 0] ∧
    List.ofFn cab = [2, 0, 1] ∧ List.ofFn cba = [2, 1, 0] := by decide +kernel

private theorem marginalVector_eq_of_costs (e : Order3) (a b : Fin 3 → ℕ)
    (ha : ∀ i, facilityCostNat (insert i (predecessors e i)) = a i)
    (hb : ∀ i, facilityCostNat (predecessors e i) = b i) :
    marginalVector facilityCost e = fun i => (a i : ℝ) - b i := by
  funext i
  rw [marginalVector, cost_coe, cost_coe, ha, hb]

private theorem marginal_abc : marginalVector facilityCost abc = ![4, 2, 2] := by
  rw [marginalVector_eq_of_costs abc ![4, 6, 8] ![0, 4, 6] (by decide +kernel) (by decide +kernel)]
  funext i; fin_cases i <;> norm_num

private theorem marginal_acb : marginalVector facilityCost acb = ![4, 1, 3] := by
  rw [marginalVector_eq_of_costs acb ![4, 8, 7] ![0, 7, 4] (by decide +kernel) (by decide +kernel)]
  funext i; fin_cases i <;> norm_num

private theorem marginal_bac : marginalVector facilityCost bac = ![3, 3, 2] := by
  rw [marginalVector_eq_of_costs bac ![6, 3, 8] ![3, 0, 6] (by decide +kernel) (by decide +kernel)]
  funext i; fin_cases i <;> norm_num

private theorem marginal_bca : marginalVector facilityCost bca = ![4, 3, 1] := by
  rw [marginalVector_eq_of_costs bca ![8, 3, 4] ![4, 0, 3] (by decide +kernel) (by decide +kernel)]
  funext i; fin_cases i <;> norm_num

private theorem marginal_cab : marginalVector facilityCost cab = ![4, 1, 3] := by
  rw [marginalVector_eq_of_costs cab ![7, 8, 3] ![3, 7, 0] (by decide +kernel) (by decide +kernel)]
  funext i; fin_cases i <;> norm_num

private theorem marginal_cba : marginalVector facilityCost cba = ![4, 1, 3] := by
  rw [marginalVector_eq_of_costs cba ![8, 4, 3] ![4, 3, 0] (by decide +kernel) (by decide +kernel)]
  funext i; fin_cases i <;> norm_num

-- Independent finite enumeration of the three incremental sums over all six orders.
example : ∀ i : Fin 3, ∑ e : Order3,
    (facilityCostNat (insert i (predecessors e i)) - facilityCostNat (predecessors e i)) =
      ![23, 11, 14] i := by decide +kernel

-- The four core orders and the two blocking pairs from the exact incremental profiles.
example : IsGammaCore facilityCost 1 (marginalVector facilityCost abc) ∧
    IsGammaCore facilityCost 1 (marginalVector facilityCost acb) ∧
    IsGammaCore facilityCost 1 (marginalVector facilityCost cab) ∧
    IsGammaCore facilityCost 1 (marginalVector facilityCost cba) := by
  rw [marginal_abc, marginal_acb, marginal_cab, marginal_cba]
  exact ⟨isGammaCore_facilityCost_four_two_two, isGammaCore_facilityCost_four_one_three,
    isGammaCore_facilityCost_four_one_three, isGammaCore_facilityCost_four_one_three⟩

example : ¬ IsGammaCore facilityCost 1 (marginalVector facilityCost bac) ∧
    ¬ IsGammaCore facilityCost 1 (marginalVector facilityCost bca) := by
  rw [marginal_bac, marginal_bca]
  constructor
  · intro h
    have hb := h.noOvercharge ({1, 2} : Finset (Fin 3))
    rw [facilityCost_table.2.2.2.2.1, sum_pair (by decide)] at hb
    norm_num at hb
  · intro h
    have hb := h.noOvercharge ({0, 1} : Finset (Fin 3))
    rw [facilityCost_table.2.2.2.1, sum_pair (by decide)] at hb
    norm_num at hb

example : (∑ i ∈ ({1, 2} : Finset (Fin 3)), shapleyFormula facilityCost i) = 25 / 6 ∧
    facilityCost.charFun ↑({1, 2} : Finset (Fin 3)) = 4 := by
  rw [shapleyFormula_facilityCost, sum_pair (by decide), facilityCost_table.2.2.2.2.1]
  norm_num

-- The Shapley shares recover the full cost `8 = c(abc)`.
example : ∑ i, shapleyFormula facilityCost i = facilityCost.charFun Set.univ := by
  rw [shapleyFormula_facilityCost, Fin.sum_univ_three, facilityCost_table.2.2.2.2.2.2]
  norm_num

-- `{b, c}` is the only rejecting pair: `{a, b}` pays `17/3 ≤ 6` and `{a, c}` pays `37/6 ≤ 7`.
example : ∑ i ∈ ({0, 1} : Finset (Fin 3)), shapleyFormula facilityCost i ≤
      facilityCost.charFun ↑({0, 1} : Finset (Fin 3)) ∧
    ∑ i ∈ ({0, 2} : Finset (Fin 3)), shapleyFormula facilityCost i ≤
      facilityCost.charFun ↑({0, 2} : Finset (Fin 3)) := by
  rw [shapleyFormula_facilityCost, facilityCost_table.2.2.2.1, facilityCost_table.2.2.2.2.2.1,
    sum_pair (by decide), sum_pair (by decide)]
  norm_num

-- Each agent's Shapley share is at most its standalone cost.
example : shapleyFormula facilityCost 0 ≤ facilityCost.charFun ↑({0} : Finset (Fin 3)) ∧
    shapleyFormula facilityCost 1 ≤ facilityCost.charFun ↑({1} : Finset (Fin 3)) ∧
    shapleyFormula facilityCost 2 ≤ facilityCost.charFun ↑({2} : Finset (Fin 3)) := by
  rw [shapleyFormula_facilityCost, facilityCost_table.1, facilityCost_table.2.1,
    facilityCost_table.2.2.1]
  norm_num

/-! ### The cost core -/

-- Mistake: the equal split is not a core allocation, since `{b, c}` would pay `16/3 > 4`.
example : ¬ IsGammaCore facilityCost 1 ![8 / 3, 8 / 3, 8 / 3] := by
  intro h
  have := h.noOvercharge {1, 2}
  rw [facilityCost_table.2.2.2.2.1, sum_pair (by decide)] at this
  norm_num at this

-- In worth orientation, `-α` is a core allocation of `-c` for each cost-core allocation `α`, so
-- by the Bondareva–Shapley theorem the negated cost game is balanced.
example : IsBalanced (-facilityCost) :=
  (bondareva_shapley _).1
    ⟨_, (isGammaCore_one_iff_isCoreAllocation facilityCost _).1 isGammaCore_facilityCost_four_two_two⟩
