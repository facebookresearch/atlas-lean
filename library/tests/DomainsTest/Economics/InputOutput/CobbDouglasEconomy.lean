/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InputOutput.CobbDouglasEconomy
import Mathlib.Tactic

/-!
# Tests for the Cobb–Douglas input–output economy

Two economies with two sectors, labor share `1/2` and point-mass shock laws:

* in `swapEconomy` each sector uses only the other's good, `W = [[0, 1], [1, 0]]`: both degrees are
  `1`, the average degree is `1`, the coefficient of variation is `0` and the influence vector is
  `(1/2, 1/2)`;
* in `starEconomy` both sectors use only good `0`, `W = [[1, 0], [1, 0]]`: the degrees are `2` and
  `0`, the average degree is `1`, the coefficient of variation is `√2` and the influence vector is
  `(3/4, 1/4)`.

In each, `[I - (1-α) Wᵀ] u = 𝟙` for `u = (2, 2)` and `u = (3, 1)`, so the influence vector is
`(α/n) u`. In the economy `oneSector` with one sector, `W = [[1]]`, `α = 1/2` and no shock, the
prices `p = 1`, the wage `h = 1/4`, consumption `c = 1/4`, labor `ℓ = 1`, output `x = 1/2` and
input `x₁₁ = 1/4` form a competitive equilibrium: the profit `√(ℓ y) - ℓ/4 - y` is at most `0` by
the inequality of arithmetic and geometric means, and is `0` at the plan, so the household's
income is `1/4`.
-/

namespace DomainsTest.Economics.InputOutput.CobbDouglasEconomy

open Domains.Economics.InputOutput.CobbDouglasEconomy Matrix MeasureTheory

-- If `[I - (1-α) Wᵀ] u = 𝟙`, the influence vector is `(α/n) u`.
theorem influenceVector_eq_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Economy ι}
    {u : ι → ℝ} (hu : (1 - (1 - E.α) • E.Wᵀ) *ᵥ u = fun _ => 1) :
    E.influenceVector = (E.α / Fintype.card ι) • u := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp E.isUnit_one_sub_smul_transpose
  rw [Economy.influenceVector, ← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

-- Two sectors with labor share `1/2`, input–output matrix `W` and point-mass shock laws.
noncomputable def twoSector (W : Matrix (Fin 2) (Fin 2) ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j = 1) : Economy (Fin 2) where
  α := 1 / 2
  α_pos := by norm_num
  α_lt_one := by norm_num
  W := W
  W_nonneg := hW
  rowSum_eq_one := hrow
  F := fun _ => Measure.dirac 0
  isProbabilityMeasure_F := fun _ => inferInstance
  A := 1
  A_pos := one_pos

noncomputable def swapEconomy : Economy (Fin 2) :=
  twoSector !![0, 1; 1, 0] (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by intro i; fin_cases i <;> simp [Fin.sum_univ_two])

noncomputable def starEconomy : Economy (Fin 2) :=
  twoSector !![1, 0; 1, 0] (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by intro i; fin_cases i <;> simp [Fin.sum_univ_two])

theorem swap_degree (i : Fin 2) : swapEconomy.degree i = 1 := by
  fin_cases i <;> simp [Economy.degree, swapEconomy, twoSector, Fin.sum_univ_two]

theorem swap_averageDegree : swapEconomy.averageDegree = 1 := by
  simp only [Economy.averageDegree, swap_degree]
  norm_num

example : swapEconomy.coefficientOfVariation = 0 := by
  simp [Economy.coefficientOfVariation, swap_degree, swap_averageDegree]

example : swapEconomy.influenceVector = fun _ => 1 / 2 := by
  rw [influenceVector_eq_of_mulVec (u := ![2, 2])]
  · ext i
    fin_cases i <;> simp [swapEconomy, twoSector]
  · ext i
    fin_cases i <;>
      norm_num [swapEconomy, twoSector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.one_apply]

theorem star_degree_zero : starEconomy.degree 0 = 2 := by
  simp [Economy.degree, starEconomy, twoSector, Fin.sum_univ_two]
  norm_num

theorem star_degree_one : starEconomy.degree 1 = 0 := by
  simp [Economy.degree, starEconomy, twoSector, Fin.sum_univ_two]

theorem star_averageDegree : starEconomy.averageDegree = 1 := by
  simp only [Economy.averageDegree, Fin.sum_univ_two, star_degree_zero, star_degree_one]
  norm_num

example : starEconomy.coefficientOfVariation = Real.sqrt 2 := by
  simp only [Economy.coefficientOfVariation, Fin.sum_univ_two, star_degree_zero,
    star_degree_one, star_averageDegree]
  norm_num

example : starEconomy.influenceVector = ![3 / 4, 1 / 4] := by
  rw [influenceVector_eq_of_mulVec (u := ![3, 1])]
  · ext i
    fin_cases i <;> simp [starEconomy, twoSector] <;> norm_num
  · ext i
    fin_cases i <;>
      norm_num [starEconomy, twoSector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.one_apply]

-- One sector with `W = [[1]]`, labor share `1/2` and a point-mass shock law.
noncomputable def oneSector : Economy Unit where
  α := 1 / 2
  α_pos := by norm_num
  α_lt_one := by norm_num
  W := fun _ _ => 1
  W_nonneg := fun _ _ => zero_le_one
  rowSum_eq_one := fun _ => by simp
  F := fun _ => Measure.dirac 0
  isProbabilityMeasure_F := fun _ => inferInstance
  A := 1
  A_pos := one_pos

-- With no shock, the output is `√ℓ √y`.
theorem oneSector_output (l : ℝ) (y : Unit → ℝ) :
    oneSector.output 0 () l y = Real.sqrt l * Real.sqrt (y ()) := by
  simp [Economy.output, oneSector, Real.sqrt_eq_rpow]
  norm_num

-- The profit at the prices `1` and the wage `1/4` is at most `0`.
theorem oneSector_profit_le (l : ℝ) (y : Unit → ℝ) (hl : 0 ≤ l) (hy : 0 ≤ y ()) :
    oneSector.profit 0 (fun _ => 1) (1 / 4) () l y ≤ 0 := by
  simp only [Economy.profit, oneSector_output, Finset.univ_unique, Finset.sum_singleton,
    PUnit.default_eq_unit, one_mul]
  nlinarith [sq_nonneg (Real.sqrt l / 2 - Real.sqrt (y ())), Real.sq_sqrt hl, Real.sq_sqrt hy]

theorem oneSector_profit_plan :
    oneSector.profit 0 (fun _ => 1) (1 / 4) () 1 (fun _ => 1 / 4) = 0 := by
  have h : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  simp only [Economy.profit, oneSector_output, Real.sqrt_one, h, Finset.univ_unique,
    Finset.sum_singleton]
  norm_num

-- A competitive equilibrium of the one-sector economy.
example : oneSector.IsCompetitiveEquilibrium 0 (fun _ => 1) (1 / 4) (fun _ => 1 / 4) (fun _ => 1)
    (fun _ => 1 / 2) (fun _ _ => 1 / 4) := by
  have hsum : ∀ f : Unit → ℝ, ∑ i, f i = f () := fun f => by simp
  have hprofit : ∑ i, oneSector.profit 0 (fun _ => 1) (1 / 4) i ((fun _ => (1 : ℝ)) i)
      ((fun _ _ => (1 / 4 : ℝ)) i) = 0 := by
    rw [hsum]
    exact oneSector_profit_plan
  refine ⟨⟨⟨fun _ => by norm_num, ?_⟩, fun c' ⟨hc', hbud⟩ => ?_⟩, fun i => ⟨⟨zero_le_one,
    fun _ => by norm_num, fun l' y' hl' hy' => ?_⟩, ?_⟩, fun i => ?_, by simp⟩
  · rw [hprofit, dotProduct, hsum]
    norm_num
  · rw [hprofit, dotProduct, hsum] at hbud
    simp only [Economy.utility, MathlibExt.Economics.Producer.cobbDouglas, oneSector,
      Finset.univ_unique, Finset.prod_singleton, Fintype.card_unit, Nat.cast_one, div_one,
      Real.rpow_one, one_mul, PUnit.default_eq_unit]
    linarith
  · cases i
    rw [oneSector_profit_plan]
    exact oneSector_profit_le l' y' hl' (hy' ())
  · cases i
    have h : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    rw [oneSector_output, Real.sqrt_one, h]
    norm_num
  · rw [hsum]
    norm_num

end DomainsTest.Economics.InputOutput.CobbDouglasEconomy
