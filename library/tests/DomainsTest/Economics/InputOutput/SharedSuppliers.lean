/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InputOutput.SharedSuppliers
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for ordered customer pairs and the orientation of input shares. -/

open Domains.Economics.InputOutput.CobbDouglasEconomy MeasureTheory SharedSuppliers

-- With only two sectors there is no pair of distinct customers other than the supplier.
example (E : Economy (Fin 2)) : coefficient E = 0 := by
  rw [(rules E).2.2.2, Fin.sum_univ_two]
  simp [Fin.sum_univ_two]

-- The degrees are (2, 1/2, 1/2). Only supplier 0 has two other customers.
private noncomputable def network : Economy (Fin 3) where
  α := 1 / 2
  α_pos := by norm_num
  α_lt_one := by norm_num
  W := !![1, 0, 0; 1 / 2, 1 / 2, 0; 1 / 2, 0, 1 / 2]
  W_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  rowSum_eq_one := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  F := fun _ ↦ Measure.dirac 0
  isProbabilityMeasure_F := fun _ ↦ inferInstance
  A := 1
  A_pos := one_pos

-- Each ordering of customers 1 and 2 contributes 1/16.
example : coefficient network = 1 / 8 := by
  rw [(rules network).2.2.2]
  norm_num [Fin.sum_univ_three, Economy.degree, network]
