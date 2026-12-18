/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ExternalRegretComputations
import CSLibExt.MachineLearning.ExternalRegretMatrixGame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Cslib.MachineLearning

open Convexity Matrix
open MathlibExt.GameTheory.Regret (externalRegret externalRegret_le_iff_forall_comparator_gap_le)

-- Row losses 1 and 3 against the only column. The complementary losses are 4 and 2.
private def rowLoss : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 1 else 3
private def colLoss : Matrix (Fin 1) (Fin 2) ℝ := fun j i => 5 - rowLoss i j

private noncomputable def rows : Fin 2 → StdSimplex ℝ (Fin 2) := fun t => StdSimplex.single t
private noncomputable def cols : Fin 2 → StdSimplex ℝ (Fin 1) := fun _ => StdSimplex.single 0

private theorem row_stage (x : StdSimplex ℝ (Fin 2)) (y : StdSimplex ℝ (Fin 1)) :
    x.weights ⬝ᵥ (rowLoss *ᵥ y.weights) = 1 + 2 * x.weights 1 := by
  have hy := y.total_of_fintype
  rw [Fin.sum_univ_one] at hy
  have hx := x.total_of_fintype
  rw [Fin.sum_univ_two] at hx
  norm_num [dotProduct, mulVec, rowLoss, Fin.sum_univ_two, hy]
  linarith

private theorem column_stage (x : StdSimplex ℝ (Fin 2)) (y : StdSimplex ℝ (Fin 1)) :
    y.weights ⬝ᵥ (colLoss *ᵥ x.weights) = 4 - 2 * x.weights 1 := by
  have hy := y.total_of_fintype
  rw [Fin.sum_univ_one] at hy
  have hx := x.total_of_fintype
  rw [Fin.sum_univ_two] at hx
  norm_num [dotProduct, mulVec, colLoss, rowLoss, Fin.sum_univ_two, hy]
  linarith

private theorem row_value :
    (⨅ x : StdSimplex ℝ (Fin 2), ⨆ y : StdSimplex ℝ (Fin 1),
      x.weights ⬝ᵥ (rowLoss *ᵥ y.weights)) = 1 := by
  simp only [row_stage, ciSup_const]
  have h (x : StdSimplex ℝ (Fin 2)) : 1 ≤ 1 + 2 * x.weights 1 := by
    linarith [x.weights_nonneg (1 : Fin 2)]
  refine le_antisymm ?_ (le_ciInf h)
  simpa using ciInf_le ⟨1, Set.forall_mem_range.2 h⟩ (StdSimplex.single (0 : Fin 2))

private theorem column_value :
    (⨅ y : StdSimplex ℝ (Fin 1), ⨆ x : StdSimplex ℝ (Fin 2),
      y.weights ⬝ᵥ (colLoss *ᵥ x.weights)) = 4 := by
  simp only [column_stage, ciInf_const]
  have h (x : StdSimplex ℝ (Fin 2)) : 4 - 2 * x.weights 1 ≤ 4 := by
    linarith [x.weights_nonneg (1 : Fin 2)]
  refine le_antisymm (ciSup_le h) ?_
  simpa using le_ciSup ⟨4, Set.forall_mem_range.2 h⟩ (StdSimplex.single (0 : Fin 2))

private theorem row_total : (∑ t, (rows t).weights ⬝ᵥ (rowLoss *ᵥ (cols t).weights)) = 4 := by
  simp only [Fin.sum_univ_two, row_stage]
  norm_num [rows]

private theorem column_total : (∑ t, (cols t).weights ⬝ᵥ (colLoss *ᵥ (rows t).weights)) = 6 := by
  simp only [Fin.sum_univ_two, column_stage]
  norm_num [rows]

-- Independently compute both regrets using the losses of every pure comparator.
-- The best row would have incurred 2 instead of 4; the sole column incurs 6 in either case.
private theorem row_comparator_gap :
    (∑ t, (rows t).weights ⬝ᵥ (rowLoss *ᵥ (cols t).weights)) -
      min (∑ t, (rowLoss *ᵥ (cols t).weights) 0) (∑ t, (rowLoss *ᵥ (cols t).weights) 1) = 2 := by
  rw [row_total]
  norm_num [rowLoss, mulVec, dotProduct, cols, Fin.sum_univ_two]

private theorem column_comparator_gap :
    (∑ t, (cols t).weights ⬝ᵥ (colLoss *ᵥ (rows t).weights)) -
      (∑ t, (colLoss *ᵥ (rows t).weights) 0) = 0 := by
  rw [column_total]
  norm_num [colLoss, rowLoss, mulVec, dotProduct, rows, Fin.sum_univ_two]

-- The values add to 5. Row play saturates the upper endpoint 1 + 2/2.
-- In the swapped game the same play saturates the lower endpoint 4 - 2/2.
example :
    (⨅ y : StdSimplex ℝ (Fin 1), ⨆ x : StdSimplex ℝ (Fin 2),
      y.weights ⬝ᵥ (colLoss *ᵥ x.weights)) =
      5 - (⨅ x : StdSimplex ℝ (Fin 2), ⨆ y : StdSimplex ℝ (Fin 1),
        x.weights ⬝ᵥ (rowLoss *ᵥ y.weights)) := by
  rw [column_value, row_value]
  norm_num

example :
    let L₁ := (∑ t, (rows t).weights ⬝ᵥ (rowLoss *ᵥ (cols t).weights)) / (2 : ℝ)
    let L₂ := (∑ t, (cols t).weights ⬝ᵥ (colLoss *ᵥ (rows t).weights)) / (2 : ℝ)
    L₁ ∈ Set.Icc (1 - 0 / 2) (1 + 2 / 2) ∧ L₁ = 1 + 2 / 2 ∧
    L₂ ∈ Set.Icc (4 - 2 / 2) (4 + 0 / 2) ∧ L₂ = 4 - 2 / 2 := by
  dsimp only
  rw [row_total, column_total]
  norm_num [Set.mem_Icc]

-- Turn the independent gap calculations into the actual regret premises.
private theorem row_regret_le :
    externalRegret (fun t => (rows t).weights) (fun t => rowLoss *ᵥ (cols t).weights) ≤ 2 := by
  apply (externalRegret_le_iff_forall_comparator_gap_le _ _ _).mpr
  rw [Fin.forall_fin_two]
  have hgap := row_comparator_gap
  simp only [dotProduct] at hgap
  rw [← hgap]
  exact ⟨sub_le_sub_left (min_le_left _ _) _, sub_le_sub_left (min_le_right _ _) _⟩

private theorem column_regret_le :
    externalRegret (fun t => (cols t).weights) (fun t => colLoss *ᵥ (rows t).weights) ≤ 0 := by
  apply (externalRegret_le_iff_forall_comparator_gap_le _ _ _).mpr
  intro a
  rw [Subsingleton.elim a (0 : Fin 1)]
  simpa only [dotProduct] using column_comparator_gap.le

example :
    ((∑ t, (rows t).weights ⬝ᵥ (rowLoss *ᵥ (cols t).weights)) / 2) ∈
      Set.Icc (1 - 0 / 2) (1 + 2 / 2) ∧
    (∑ t, (cols t).weights ⬝ᵥ (colLoss *ᵥ (rows t).weights)) / 2 ≤ 4 := by
  obtain ⟨rowBound, colBound⟩ :=
    (average_loss_bounds_of_external_regret rowLoss 5).2 (by decide) rows cols 2 0
  have r := rowBound row_regret_le
  obtain ⟨s, t⟩ := colBound column_regret_le
  rw [row_value] at r s t
  exact ⟨⟨by simpa using t, by simpa using r⟩, by norm_num at s ⊢; exact s⟩

-- Client with only a column guarantee: in the swapped game the nonzero column regret
-- gives the lower endpoint 3 for the row and the upper endpoint 2 for the column.
example :
    (∑ t, (rows t).weights ⬝ᵥ (rowLoss *ᵥ (cols t).weights)) / 2 ≤ 2 ∧
    3 ≤ (∑ t, (cols t).weights ⬝ᵥ (colLoss *ᵥ (rows t).weights)) / 2 := by
  have hflip : (fun i j => 5 - colLoss j i : Matrix (Fin 2) (Fin 1) ℝ) = rowLoss := by
    ext i j
    exact sub_sub_cancel _ _
  have h := ((average_loss_bounds_of_external_regret colLoss 5).2 (by decide) cols rows 0 2).2
  rw [hflip, column_value] at h
  simpa only [Nat.cast_ofNat, show (5 : ℝ) - 4 + 2 / 2 = 2 by norm_num,
    show (4 : ℝ) - 2 / 2 = 3 by norm_num] using h row_regret_le

-- Signed costs and the minimum horizon: one action per player, one round, zero regret.
example :
    let p : StdSimplex ℝ (Fin 1) := StdSimplex.single 0
    let M : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => -2
    let v := ⨅ x : StdSimplex ℝ (Fin 1), ⨆ y : StdSimplex ℝ (Fin 1),
      x.weights ⬝ᵥ (M *ᵥ y.weights)
    (∑ _ : Fin 1, p.weights ⬝ᵥ (M *ᵥ p.weights)) / (1 : ℝ) ∈ Set.Icc v v := by
  have h (x y : StdSimplex ℝ (Fin 1)) :
      x.weights ⬝ᵥ ((fun _ _ => -2 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y.weights) = -2 := by
    have hx := x.total_of_fintype
    rw [Fin.sum_univ_one] at hx
    have hy := y.total_of_fintype
    rw [Fin.sum_univ_one] at hy
    norm_num [dotProduct, mulVec, hx, hy]
  dsimp only
  simp only [Fin.sum_univ_one, div_one, h, ciSup_const, ciInf_const, Set.mem_Icc, le_refl, and_self]

-- Public client for signed costs at the minimum horizon; both regrets are zero.
example :
    let p : StdSimplex ℝ (Fin 1) := StdSimplex.single 0
    let M : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => -2
    let N : Matrix (Fin 1) (Fin 1) ℝ := fun j i => 0 - M i j
    let v := ⨅ x : StdSimplex ℝ (Fin 1), ⨆ y : StdSimplex ℝ (Fin 1),
      x.weights ⬝ᵥ (M *ᵥ y.weights)
    (⨅ y : StdSimplex ℝ (Fin 1), ⨆ x : StdSimplex ℝ (Fin 1),
      y.weights ⬝ᵥ (N *ᵥ x.weights)) = 0 - v ∧
    (∑ _ : Fin 1, p.weights ⬝ᵥ (M *ᵥ p.weights)) ∈ Set.Icc v v ∧
    (∑ _ : Fin 1, p.weights ⬝ᵥ (N *ᵥ p.weights)) ≤ 0 - v := by
  intro p M N v
  have regret_le (A : Matrix (Fin 1) (Fin 1) ℝ) :
      externalRegret (fun _ : Fin 1 => p.weights) (fun _ => A *ᵥ p.weights) ≤ 0 := by
    apply (externalRegret_le_iff_forall_comparator_gap_le _ _ _).mpr
    intro a
    rw [Subsingleton.elim a (0 : Fin 1)]
    simp [p]
  have game := average_loss_bounds_of_external_regret M 0
  obtain ⟨rowBound, colBound⟩ := game.2 (by decide) (fun _ : Fin 1 => p) (fun _ => p) 0 0
  have hrow := rowBound (regret_le M)
  obtain ⟨hcol, hlower⟩ := colBound (regret_le N)
  refine ⟨game.1, ⟨?_, ?_⟩, ?_⟩
  · simpa only [Nat.cast_one, div_one, sub_zero] using hlower
  · simpa only [Nat.cast_one, div_one, add_zero] using hrow
  · simpa only [Nat.cast_one, div_one, add_zero] using hcol

end Cslib.MachineLearning
