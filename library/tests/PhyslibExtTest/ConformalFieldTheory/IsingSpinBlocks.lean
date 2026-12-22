/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ConformalFieldTheory.IsingSpinBlocks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Diagnostics for the reduced Ising four-spin blocks. -/

open ConformalFieldTheory.Ising

private lemma sqrt_one_sub_example : Real.sqrt (1 - (576 / 625 : ℝ)) = 7 / 25 := by
  convert Real.sqrt_sq (show (0 : ℝ) ≤ 7 / 25 by norm_num) using 1
  congr 1
  norm_num

-- A nondegenerate cross ratio where both channel values are rational.
example : blockPlus (576 / 625) = 4 / 5 := by
  rw [blockPlus, spinBlock, sqrt_one_sub_example]
  rw [show (1 + (1 : ℝ) * (7 / 25)) / 2 = (4 / 5 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

example : blockMinus (576 / 625) = 3 / 5 := by
  rw [blockMinus, spinBlock, sqrt_one_sub_example]
  rw [show (1 + (-1 : ℝ) * (7 / 25)) / 2 = (3 / 5 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

-- The ordered Wronskian distinguishes the two channels and fixes its normalization.
example : blockWronskian (576 / 625) = 625 / 672 := by
  rw [blockWronskian_eq (by norm_num), sqrt_one_sub_example]
  have h : Real.sqrt (576 / 625 : ℝ) = 24 / 25 := by
    convert Real.sqrt_sq (show (0 : ℝ) ≤ 24 / 25 by norm_num) using 1
    congr 1
    norm_num
  rw [h]
  norm_num

-- Both open-interval branches solve the BPZ equation.
example : bpzOperator blockPlus (1 / 2) = 0 :=
  spinBlock_bpz (Or.inl rfl) (by norm_num)

example : bpzOperator blockMinus (1 / 2) = 0 :=
  spinBlock_bpz (Or.inr rfl) (by norm_num)

-- A constant function detects the nonzero zeroth-order term of the operator.
example : bpzOperator (fun _ => 1) (1 / 2) = 1 / 16 := by
  norm_num [bpzOperator]

-- The closed-interval crossing hypothesis matters for the total real square root.
example : blockPlus (1 - 2) ≠ (blockPlus 2 + blockMinus 2) / Real.sqrt 2 := by
  have h₂ : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (-1 : ℝ) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  have hp : blockPlus 2 = blockPlus 1 := by norm_num [blockPlus, spinBlock, hn]
  have hm : blockMinus 2 = blockMinus 1 := by norm_num [blockMinus, spinBlock, hn]
  have hr : (blockPlus 2 + blockMinus 2) / Real.sqrt 2 = 1 := by
    rw [hp, hm, blockPlus_one, blockMinus_one]
    field_simp
    nlinarith
  have hl : blockPlus (1 - 2) ^ 2 = (1 + Real.sqrt 2) / 2 := by
    convert Real.sq_sqrt (show 0 ≤ (1 + Real.sqrt (2 : ℝ)) / 2 by positivity) using 1
    norm_num [blockPlus, spinBlock]
  intro h
  rw [hr] at h
  rw [h] at hl
  nlinarith

#print axioms ConformalFieldTheory.Ising.hasDerivAt_spinBlock
#print axioms ConformalFieldTheory.Ising.differentiableAt_deriv_spinBlock
#print axioms ConformalFieldTheory.Ising.spinBlock_bpz
#print axioms ConformalFieldTheory.Ising.blockPlus_crossing
#print axioms ConformalFieldTheory.Ising.blockMinus_crossing
#print axioms ConformalFieldTheory.Ising.blockWronskian_eq
#print axioms ConformalFieldTheory.Ising.blockWronskian_pos
#print axioms ConformalFieldTheory.Ising.blockWronskian_eq_greenKernel
