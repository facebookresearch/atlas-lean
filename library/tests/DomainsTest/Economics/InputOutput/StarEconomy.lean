/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.InputOutput.StarEconomy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix MeasureTheory Domains.Economics.InputOutput.CobbDouglasEconomy

-- In any one-sector economy the only row must put all its weight on that sector.
example (E : Economy Unit) : E.influenceVector () = 1 := by
  have h : ∀ i j, E.W i j = if j = () then 1 else 0 := by
    rintro ⟨⟩ ⟨⟩
    simpa using E.rowSum_eq_one ()
  rw [(StarEconomy.star E () h).2.2]
  simp

-- Sector 2 supplies all three sectors, with labor share 1/3.
private noncomputable def economy : Economy (Fin 3) where
  α := 1 / 3
  α_pos := by norm_num
  α_lt_one := by norm_num
  W _ j := if j = 2 then 1 else 0
  W_nonneg _ j := by split <;> simp
  rowSum_eq_one _ := by simp
  F _ := Measure.dirac 0
  isProbabilityMeasure_F _ := inferInstance
  A := 1
  A_pos := zero_lt_one

example : economy.influenceVector = ![1 / 9, 1 / 9, 7 / 9] := by
  rw [(StarEconomy.star economy 2 (fun _ _ ↦ rfl)).2.2]
  funext i
  fin_cases i <;> norm_num [economy, Pi.single_apply]

-- The inverse has an extra entry in the supplier's row, not its column.
example : let L := (1 - (1 - economy.α) • economy.Wᵀ)⁻¹
    L 2 0 = 2 ∧ L 0 2 = 0 := by
  dsimp only
  rw [(StarEconomy.star economy 2 (fun _ _ ↦ rfl)).2.1]
  norm_num [economy, Matrix.one_apply, Matrix.transpose]
