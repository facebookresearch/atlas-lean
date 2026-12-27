/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber

/-! ### Repeated sites -/

-- Two copies of the site `(1, 2, 6)` of `ℝ³/ℝ𝟙` have the single Fermat–Weber point `(-2, -1, 3)`,
-- the representative of the site with coordinate sum zero.
example : fermatWeberSet (fun _ : Fin 2 => ![(1 : ℝ), 2, 6]) = {![-2, -1, 3]} := by
  rw [fermatWeberSet_const (by norm_num)]
  congr 1
  funext i
  fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-! ### Two sites in `ℝ³/ℝ𝟙` -/

private def twoSites : Fin 2 → Fin 3 → ℝ := ![0, ![3, 0, 0]]

private theorem twoSites_bounds (y : Fin 3 → ℝ) (hy : y ∈ zeroSumHyperplane (Fin 3)) :
    fwObjective twoSites y =
      3 * (⨆ i, (twoSites 0 i - y i)) + 3 * (⨆ i, (twoSites 1 i - y i)) - 3 ∧
    -y 1 ≤ ⨆ i, (twoSites 0 i - y i) ∧ -y 2 ≤ ⨆ i, (twoSites 0 i - y i) ∧
    3 - y 0 ≤ ⨆ i, (twoSites 1 i - y i) ∧ -y 1 ≤ ⨆ i, (twoSites 1 i - y i) ∧
    -y 2 ≤ ⨆ i, (twoSites 1 i - y i) := by
  have hy' := mem_zeroSumHyperplane.1 hy
  rw [Fin.sum_univ_three] at hy'
  have b0 (i : Fin 3) := le_ciSup (Finite.bddAbove_range fun i => twoSites 0 i - y i) i
  have b1 (i : Fin 3) := le_ciSup (Finite.bddAbove_range fun i => twoSites 1 i - y i) i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fwObjective_def, Fin.sum_univ_two, tropDist_def, tropDist_def]
    simp only [Fin.sum_univ_three, Fintype.card_fin]
    simp [twoSites]
    linarith
  · simpa [twoSites] using b0 1
  · simpa [twoSites] using b0 2
  · simpa [twoSites] using b1 0
  · simpa [twoSites] using b1 1
  · simpa [twoSites] using b1 2

-- The sites `0` and `(3, 0, 0)` of `ℝ³/ℝ𝟙` have the single Fermat–Weber point `(2, -1, -1)`, the
-- representative in `H` of the second site.
example : fermatWeberSet twoSites = {![2, -1, -1]} := by
  set u : Fin 3 → ℝ := ![2, -1, -1]
  have hu : u ∈ zeroSumHyperplane (Fin 3) := by
    rw [mem_zeroSumHyperplane, Fin.sum_univ_three]
    norm_num [u]
  have h0 : (⨆ i, (twoSites 0 i - u i)) = 1 :=
    le_antisymm (ciSup_le fun i => by fin_cases i <;> norm_num [twoSites, u])
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by norm_num [twoSites, u]))
  have h1 : (⨆ i, (twoSites 1 i - u i)) = 1 :=
    le_antisymm (ciSup_le fun i => by fin_cases i <;> norm_num [twoSites, u])
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by norm_num [twoSites, u]))
  have hval : fwObjective twoSites u = 3 := by
    rw [(twoSites_bounds u hu).1, h0, h1]
    norm_num
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    rw [mem_fermatWeberSet] at hy
    have hle := hy.2 u hu
    obtain ⟨he, a1, a2, b0, b1, b2⟩ := twoSites_bounds y hy.1
    have hy' := mem_zeroSumHyperplane.1 hy.1
    rw [Fin.sum_univ_three] at hy'
    rw [he, hval] at hle
    have y0 : y 0 = 2 := by linarith
    have y1 : y 1 = -1 := by linarith
    have y2 : y 2 = -1 := by linarith
    funext i
    fin_cases i
    · simpa [u] using y0
    · simpa [u] using y1
    · simpa [u] using y2
  · rintro rfl
    refine mem_fermatWeberSet.2 ⟨hu, fun y hy => ?_⟩
    obtain ⟨he, a1, a2, b0, b1, b2⟩ := twoSites_bounds y hy
    have hy' := mem_zeroSumHyperplane.1 hy
    rw [Fin.sum_univ_three] at hy'
    rw [hval, he]
    linarith
