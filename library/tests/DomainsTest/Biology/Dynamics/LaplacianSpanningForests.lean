/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.LaplacianSpanningForests
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for spanning forests of labelled directed graphs -/

namespace DomainsTest.Biology.Dynamics.LaplacianSpanningForests

open Finset Domains.Biology.Dynamics.LaplacianSpanningForests
open WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted (laplacian)

/-! ### Two vertices: edges `0 → 1` of rate `2` and `1 → 0` of rate `3` -/

private def W2 : Fin 2 → Fin 2 → ℝ := ![![0, 2], ![3, 0]]

-- The entry of the Laplacian in row `i` and column `j ≠ i` is the rate of `j → i`.
example : laplacian W2 1 0 = 2 ∧ laplacian W2 0 1 = 3 ∧ laplacian W2 0 0 = -2 ∧
    laplacian W2 1 1 = -3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [laplacian, W2, Finset.sum_erase_eq_sub, Fin.sum_univ_two]

private theorem spanningForests_W2 : spanningForests W2 {0} = {![0, 0]} := by
  ext f
  simp only [mem_spanningForests, isSpanningForest_iff, mem_singleton]
  constructor
  · rintro ⟨hfix, -, -⟩
    have h0 : f 0 = 0 := (hfix 0).2 rfl
    have h1 : f 1 ≠ 1 := fun h => absurd ((hfix 1).1 h) (by decide)
    have h1' : f 1 = 0 := by
      revert h1
      generalize f 1 = x
      revert x
      decide
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1'
  · rintro rfl
    refine ⟨by decide, fun i hi => ?_, fun i => ⟨1, by fin_cases i <;> decide⟩⟩
    fin_cases i
    · exact absurd rfl hi
    · norm_num [W2]

private theorem forestsTo_W2 : forestsTo W2 {0} {0} = {![0, 0]} := by
  ext f
  rw [mem_forestsTo, spanningForests_W2]
  simp

private theorem forestWeight_W2 : forestWeight W2 {0} ![0, 0] = 3 := by
  rw [forestWeight_eq, show ({0} : Finset (Fin 2))ᶜ = {1} by decide, prod_singleton]
  norm_num [W2]

-- The sign convention of the All-Minors theorem for `A = B = {0}`: deleting row and column `0`
-- leaves `-3`, and the right side is `(-1) ^ (2 - 1 + 1 + 1)` times the weight `3` of the forest
-- `1 → 0`, whose sign is `1`.
example : ((laplacian W2).submatrix ![1] ![1]).det =
    (-1) ^ (2 - 1 + ∑ a ∈ ({0} : Finset (Fin 2)), ((a : ℕ) + 1) +
      ∑ b ∈ ({0} : Finset (Fin 2)), ((b : ℕ) + 1)) *
      ∑ F ∈ forestsTo W2 {0} {0}, (forestSign {0} {0} rfl F : ℝ) * forestWeight W2 {0} F := by
  have ha : ∀ i, ({0} : Finset (Fin 2)).orderEmbOfFin rfl i = 0 := fun i =>
    (congrFun (orderEmbOfFin_unique rfl (f := fun _ => 0) (by decide)
      (by unfold StrictMono; decide)) i).symm
  have hsign : forestSign ({0} : Finset (Fin 2)) {0} rfl ![0, 0] = 1 := by
    rw [forestSign_eq]
    refine (Matrix.det_submatrix_equiv_self (finCongr (rfl : 1 = 1)) _).symm.trans ?_
    rw [Matrix.det_fin_one]
    simp only [ha, forestRoot_eq, Fintype.card_fin]
    decide
  simp only [forestsTo_W2, sum_singleton, hsign, forestWeight_W2, Matrix.det_fin_one]
  norm_num [laplacian, W2, Finset.sum_erase_eq_sub, Fin.sum_univ_two]

-- The inverse-entry formula of Proposition 2 (`inv_laplacian_submatrix_apply` in WantedExt) for
-- `A = {0}`, where `θ` lists `{1}` and `i = j = 0`: the submatrix `[-3]` has inverse `[-1/3]`, and
-- the forest weights are `1` (no edge, roots `{0, 1}`) and `3` (the forest `1 → 0`).
example : ((laplacian W2).submatrix ![1] ![1])⁻¹ 0 0 =
    -((∑ F ∈ forestsTo W2 (insert 1 {0}) (insert 1 {0}), forestWeight W2 (insert 1 {0}) F) /
      ∑ F ∈ spanningForests W2 {0}, forestWeight W2 {0} F) := by
  have hid : (![0, 1] : Fin 2 → Fin 2) = id := by
    funext i
    fin_cases i <;> rfl
  have hroots : forestsTo W2 (insert 1 {0}) (insert 1 {0}) = {![0, 1]} := by
    ext f
    simp only [mem_forestsTo, mem_spanningForests, isSpanningForest_iff, mem_singleton]
    constructor
    · rintro ⟨⟨hfix, -, -⟩, -⟩
      funext i
      fin_cases i
      · simpa using (hfix 0).2 (by decide)
      · simpa using (hfix 1).2 (by decide)
    · rintro rfl
      refine ⟨⟨by decide, fun i hi => absurd (by fin_cases i <;> decide) hi,
        fun i => ⟨0, by fin_cases i <;> decide⟩⟩, ?_⟩
      intro x _ y _ hxy
      rwa [forestRoot_eq, forestRoot_eq, hid, Function.iterate_id] at hxy
  have hw1 : forestWeight W2 (insert 1 {0}) ![0, 1] = 1 := by
    rw [forestWeight_eq, show (insert 1 {0} : Finset (Fin 2))ᶜ = ∅ by decide, prod_empty]
  rw [hroots, spanningForests_W2, sum_singleton, sum_singleton, hw1, forestWeight_W2,
    Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
  norm_num [laplacian, W2, Finset.sum_erase_eq_sub, Fin.sum_univ_two]

/-! ### Three vertices: edges `0 → 1` of rate `5` and `0 → 2` of rate `7` -/

private def W3 : Fin 3 → Fin 3 → ℝ := ![![0, 5, 7], ![0, 0, 0], ![0, 0, 0]]

private theorem spanningForests_W3 : spanningForests W3 {1, 2} = {![1, 1, 2], ![2, 1, 2]} := by
  ext f
  simp only [mem_spanningForests, isSpanningForest_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hfix, -, -⟩
    have h1 : f 1 = 1 := (hfix 1).2 (by decide)
    have h2 : f 2 = 2 := (hfix 2).2 (by decide)
    have h0 : f 0 ≠ 0 := fun h => absurd ((hfix 0).1 h) (by decide)
    have h0' : f 0 = 1 ∨ f 0 = 2 := by
      revert h0
      generalize f 0 = x
      revert x
      decide
    rcases h0' with h | h
    · left
      funext i
      fin_cases i <;> simp [h, h1, h2]
    · right
      funext i
      fin_cases i <;> simp [h, h1, h2]
  · rintro (rfl | rfl)
    all_goals
      refine ⟨by decide, fun i hi => ?_, fun i => ⟨1, by fin_cases i <;> decide⟩⟩
      fin_cases i
      · norm_num [W3]
      all_goals exact absurd (by decide) hi

private theorem forestsTo_W3 : forestsTo W3 {0, 1} {1, 2} = {![2, 1, 2]} := by
  ext f
  rw [mem_forestsTo, spanningForests_W3]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hinj⟩
    · have h01 : (0 : Fin 3) = 1 := hinj (by simp) (by simp) (by
        simp only [forestRoot_eq, Fintype.card_fin]
        decide)
      exact absurd h01 (by decide)
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, ?_⟩
    intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    simp only [forestRoot_eq, Fintype.card_fin] at hxy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | rfl | exact absurd hxy (by decide)

private theorem card_B3 : ({0, 1} : Finset (Fin 3)).card = ({1, 2} : Finset (Fin 3)).card := by
  decide

-- A sign `-1`: for `A = {1, 2}` and `B = {0, 1}`, the only forest of `Φ_{B → A}` is `0 → 2`, under
-- which `0` reaches `2` and `1` is its own root, so `χ_F ∘ η` swaps `1` and `2`. The minor that
-- deletes the rows `0, 1` and the columns `1, 2` is the rate `7` of `0 → 2`, and the right side is
-- `(-1) ^ (3 - 2 + (2 + 3) + (1 + 2)) * (-1 * 7)`.
example : ((laplacian W3).submatrix ![2] ![0]).det =
    (-1) ^ (3 - 2 + ∑ a ∈ ({1, 2} : Finset (Fin 3)), ((a : ℕ) + 1) +
      ∑ b ∈ ({0, 1} : Finset (Fin 3)), ((b : ℕ) + 1)) *
      ∑ F ∈ forestsTo W3 {0, 1} {1, 2}, (forestSign {1, 2} {0, 1} card_B3 F : ℝ) *
        forestWeight W3 {1, 2} F := by
  have ha : ∀ i, ({1, 2} : Finset (Fin 3)).orderEmbOfFin rfl i = if (i : ℕ) = 0 then 1 else 2 :=
    fun i => (congrFun (orderEmbOfFin_unique rfl (f := fun i => if (i : ℕ) = 0 then 1 else 2)
      (by decide) (by unfold StrictMono; decide)) i).symm
  have hb : ∀ i, ({0, 1} : Finset (Fin 3)).orderEmbOfFin card_B3 i = if (i : ℕ) = 0 then 0 else 1 :=
    fun i => (congrFun (orderEmbOfFin_unique card_B3 (f := fun i => if (i : ℕ) = 0 then 0 else 1)
      (by decide) (by unfold StrictMono; decide)) i).symm
  have hsign : forestSign ({1, 2} : Finset (Fin 3)) {0, 1} card_B3 ![2, 1, 2] = -1 := by
    rw [forestSign_eq]
    refine (Matrix.det_submatrix_equiv_self (finCongr (rfl : 2 = 2)) _).symm.trans ?_
    rw [Matrix.det_fin_two]
    simp only [ha, hb, forestRoot_eq, Fintype.card_fin]
    decide
  have hweight : forestWeight W3 {1, 2} ![2, 1, 2] = 7 := by
    rw [forestWeight_eq, show ({1, 2} : Finset (Fin 3))ᶜ = {0} by decide, prod_singleton]
    norm_num [W3]
  have hexp : 3 - 2 + ∑ a ∈ ({1, 2} : Finset (Fin 3)), ((a : ℕ) + 1) +
      ∑ b ∈ ({0, 1} : Finset (Fin 3)), ((b : ℕ) + 1) = 9 := by
    decide
  rw [hexp, forestsTo_W3, sum_singleton, hsign, hweight, Matrix.det_fin_one]
  norm_num [laplacian, W3]

end DomainsTest.Biology.Dynamics.LaplacianSpanningForests
