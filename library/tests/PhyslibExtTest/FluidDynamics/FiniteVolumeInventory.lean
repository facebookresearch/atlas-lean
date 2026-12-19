/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.FiniteVolumeInventory
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the nonperiodic finite-volume inventory balance -/

open FluidDynamics.FiniteVolumeInventory
open scoped BigOperators

private def width : Fin 2 → ℝ := ![2, 3]
private def average : Fin 2 → ℝ := ![1, 2]
private def source : Fin 2 → ℝ := ![2, 1]
private def flux : Fin 3 → ℝ := ![5, 3, 2]

private theorem width_pos (i : Fin 2) : 0 < width i := by
  fin_cases i <;> norm_num [width]

-- The boundary balance contributes 9 and the width-weighted sources contribute 21.
example :
    (∑ i, width i * (average i - 3 / width i * (flux i.succ - flux i.castSucc) + 3 * source i)) -
      (∑ i, width i * average i) = 30 := by
  rw [nonperiodic_inventory_balance width average source flux 3 width_pos]
  norm_num [Fin.sum_univ_two, width, source, flux, Fin.last]

-- Check the weighted change directly from the cell updates, independently of the theorem.
example :
    (∑ i, width i * (average i - 3 / width i * (flux i.succ - flux i.castSucc) + 3 * source i)) -
      (∑ i, width i * average i) = 30 := by
  norm_num [Fin.sum_univ_two, width, average, source, flux, Fin.succ, Fin.castSucc]

-- Omitting the widths gives 13 instead of 30.
example :
    (∑ i, (average i - 3 / width i * (flux i.succ - flux i.castSucc) + 3 * source i)) -
      (∑ i, average i) = 13 := by
  norm_num [Fin.sum_univ_two, width, average, source, flux, Fin.succ, Fin.castSucc]

-- In the empty chain the two boundary faces coincide and there are no cells to sum.
example (w u r : Fin 0 → ℝ) (F : Fin 1 → ℝ) (dt : ℝ) :
    (∑ i, w i * (u i - dt / w i * (F i.succ - F i.castSucc) + dt * r i)) -
      (∑ i, w i * u i) = 0 := by
  rw [nonperiodic_inventory_balance w u r F dt (fun i => i.elim0)]
  simp
