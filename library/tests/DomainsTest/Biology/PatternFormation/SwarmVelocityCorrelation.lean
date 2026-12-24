/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.SwarmVelocityCorrelation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Worked finite swarms and the bin-endpoint conventions -/

open SwarmVelocityCorrelation Finset
open scoped InnerProductSpace

noncomputable section

-- Two frames of the same swarm. All pair distances below come from the earlier frame.
private def x : Fin 4 → ℝ := ![-1, 1, -5, 5]
private def y : Fin 4 → ℝ := ![0, 2, -6, 4]
private def v := fluctuation x y (.refl ℝ ℝ) 1

private theorem four_fit : IsCollectiveFit x y (.refl ℝ ℝ) 1 := by
  refine ⟨inferInstance, LinearMap.det_id, ?_, ?_⟩
  · intro S hS
    rw [LinearMap.det_ring] at hS
    change S 1 = 1 at hS
    have hfix (t : ℝ) : S t = t := calc
      S t = S (t • (1 : ℝ)) := by simp
      _ = t • S 1 := map_smul S t 1
      _ = t := by simp [hS]
    simp [fluctuation, hfix]
  · intro b
    norm_num [fluctuation, centered, x, y, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (b - 1)]

-- Even for exactly mirrored frames, the loss-zero reflection at unit scale is not a rotation.
example : ¬ IsCollectiveFit x (fun i => -x i) (LinearIsometryEquiv.neg ℝ) 1 := by
  intro h
  have hd := h.2.1
  rw [LinearMap.det_ring] at hd
  change (-1 : ℝ) = 1 at hd
  norm_num at hd

private theorem residuals : v = ![1, 1, -1, -1] := by
  funext i
  fin_cases i <;> norm_num [v, fluctuation, centered, x, y, Fin.sum_univ_succ]

-- A pure expansion by two plus a translation has no residual at either animal.
example (i : Fin 2) : fluctuation (![1, 3] : Fin 2 → ℝ) ![12, 16] (.refl ℝ ℝ) 2 i = 0 := by
  fin_cases i <;> norm_num [fluctuation, centered, Fin.sum_univ_succ]

private theorem energy : meanSquare v = 1 := by
  rw [residuals]
  norm_num [meanSquare, Real.inner_apply, Fin.sum_univ_succ]

private theorem units_four (i : Fin 4) : dimensionless v i = ![1, 1, -1, -1] i := by
  rw [dimensionless, energy, Real.sqrt_one, inv_one, one_smul, residuals]

private theorem near_pairs : radialPairs x (Set.Ioo 0 (0 + 3)) = {(0, 1), (1, 0)} := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [radialPairs, x, Real.dist_eq, Set.mem_Ioo]

private theorem middle_pairs : radialPairs x (Set.Ioo 2 (2 + 3)) =
    {(0, 2), (2, 0), (1, 3), (3, 1)} := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [radialPairs, x, Real.dist_eq, Set.mem_Ioo]

private theorem near_bin : connectedCorrelation x v 0 3 = some 1 := by
  classical
  simp only [connectedCorrelation, near_pairs, energy, units_four]
  norm_num [Real.inner_apply]

private theorem middle_bin : connectedCorrelation x v 2 3 = some (-1) := by
  classical
  simp only [connectedCorrelation, middle_pairs, energy, units_four]
  norm_num [Real.inner_apply]

private theorem four_crossing : IsCorrelationLength x v {0, 2} 3 2 := by
  refine ⟨⟨by simp, ⟨-1, by norm_num, middle_bin⟩,
    0, by simp, by norm_num, by norm_num, 1, by norm_num, near_bin⟩, ?_⟩
  intro r hr
  obtain ⟨hm, _, s, _, hs, hsr, _⟩ := hr
  rcases Set.mem_insert_iff.mp hm with h | h
  · linarith
  · exact le_of_eq (Set.mem_singleton_iff.mp h).symm

-- The very same fitted frames yield χ = 1/2: only the two ordered distance-two pairs enter.
example : IsCollectiveFit x y (.refl ℝ ℝ) 1 ∧ susceptibility x v ⟨2, four_crossing⟩ = 1 / 2 := by
  refine ⟨four_fit, ?_⟩
  have h : radialPairs x (Set.Iic 2) = {(0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [radialPairs, x, Real.dist_eq, Set.mem_Iic]
  simp only [susceptibility, cumulativeCorrelation, h, units_four]
  norm_num [Real.inner_apply]

-- At the diameter the most distant pair is included as well.
example : cumulativeCorrelation x v 10 = -1 := by
  apply cumulative_eq_neg_one_of_all_dist_le
  · rw [residuals]; norm_num [Fin.sum_univ_succ]
  · rw [energy]; norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [x, Real.dist_eq]

-- The distance-two pair is excluded from the open bin (0,2); an empty bin is not a zero.
example : connectedCorrelation x v 0 2 = none := by
  have h : radialPairs x (Set.Ioo 0 (0 + 2)) = ∅ := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [radialPairs, x, Real.dist_eq, Set.mem_Ioo]
  simp only [connectedCorrelation, h]
  simp

-- Even a populated bin has no measured value when all the residuals vanish.
example : connectedCorrelation x (fun _ => (0 : ℝ)) 0 3 = none := by
  simp [connectedCorrelation, meanSquare]

-- A five-animal counterexample to identifying the first crossing with the first exact zero.
private def fiveX : Fin 5 → ℝ := ![0, 1, 2, 3, 5]
private def fiveV : Fin 5 → ℝ := ![-1, 0, 1, 1, -1]
private def grid : Set ℝ := {0, 1, 2, 3, 4}

private theorem five_energy : meanSquare fiveV = 4 / 5 := by
  norm_num [meanSquare, Real.inner_apply, fiveV, Fin.sum_univ_succ]

private theorem five_product (i j : Fin 5) :
    ⟪dimensionless fiveV i, dimensionless fiveV j⟫_ℝ = fiveV i * fiveV j / (4 / 5) := by
  rw [inner_dimensionless fiveV (by rw [five_energy]; norm_num), five_energy, Real.inner_apply]

private theorem five_off_diag : (univ : Finset (Fin 5)).offDiag =
    {(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1),
     (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3)} := by
  decide

private theorem five_bins : connectedCorrelation fiveX fiveV 0 2 = some (5 / 12) ∧
    connectedCorrelation fiveX fiveV 1 2 = some (-5 / 6) ∧
    connectedCorrelation fiveX fiveV 2 2 = some (-5 / 4) ∧
    connectedCorrelation fiveX fiveV 3 2 = some 0 := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [connectedCorrelation, five_energy, five_product, radialPairs, five_off_diag] <;>
    norm_num [filter_insert, filter_singleton, fiveX, fiveV, Real.dist_eq, Set.mem_Ioo]

private theorem five_crossing : IsCorrelationLength fiveX fiveV grid 2 1 := by
  refine ⟨⟨by simp [grid], ⟨-5 / 6, by norm_num, five_bins.2.1⟩,
    0, by simp [grid], by norm_num, by norm_num, 5 / 12, by norm_num, five_bins.1⟩, ?_⟩
  intro r hr
  obtain ⟨hm, _, s, _, hs, hsr, _⟩ := hr
  simp only [grid, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with h | h | h | h | h <;> linarith

private theorem five_exact_zero : IsFirstZeroBin fiveX fiveV grid 2 3 := by
  refine ⟨⟨by simp [grid], by norm_num, five_bins.2.2.2⟩, ?_⟩
  intro r hr
  obtain ⟨hm, _, hc⟩ := hr
  simp only [grid, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [five_bins.1, five_bins.2.1, five_bins.2.2.1] at *

-- At the first crossing χ = Q(1) = 1/2; waiting for the exact zero gives Q(3) = −3/2.
example : susceptibility fiveX fiveV ⟨1, five_crossing⟩ = 1 / 2 ∧
    IsFirstZeroBin fiveX fiveV grid 2 3 ∧ cumulativeCorrelation fiveX fiveV 3 = -3 / 2 := by
  classical
  refine ⟨?_, five_exact_zero, ?_⟩ <;>
    simp only [susceptibility, cumulativeCorrelation, five_product, radialPairs, five_off_diag] <;>
    norm_num [filter_insert, filter_singleton, fiveX, fiveV, Real.dist_eq, Set.mem_Iic]

end
