/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ExpressionProgramGenerality
import Mathlib.Tactic.NormNum

/-!
# Tests for the entropy generality score of an expression program
-/

namespace DomainsTest.Biology.Omics.ExpressionProgramGenerality

open Domains.Biology.Omics.ExpressionProgramGenerality

-- Usages `1` and `3`, usages `2` and `0`, and usages `1` and `1`.
private def unequal : {u : Fin 2 → NNReal // u ≠ 0} :=
  ⟨![1, 3], fun h => by simpa using congrFun h 0⟩

private def single : {u : Fin 2 → NNReal // u ≠ 0} :=
  ⟨![2, 0], fun h => by simpa using congrFun h 0⟩

private def even : {u : Fin 2 → NNReal // u ≠ 0} :=
  ⟨![1, 1], fun h => by simpa using congrFun h 0⟩

-- Usages `1` and `3` give the shares `1 / 4` and `3 / 4`.
example : usageShare unequal 0 = 1 / 4 := by
  norm_num [unequal, usageShare, PMF.normalize_apply, tsum_fintype, Fin.sum_univ_two]

example : usageShare unequal 1 = 3 / 4 := by
  norm_num [unequal, usageShare, PMF.normalize_apply, tsum_fintype, Fin.sum_univ_two,
    div_eq_mul_inv]

-- A program used by one group only has score `0`.
example : generalityScore single = 0 := by
  have : usageShare single = PMF.pure 0 := by
    ext g
    fin_cases g <;> simp [single, usageShare, PMF.normalize_apply, tsum_fintype, Fin.sum_univ_two,
      ENNReal.mul_inv_cancel]
  rw [generalityScore, this, InformationTheory.shannonEntropy_pure]

-- A program used equally by two groups has score `1`, one bit.
example : generalityScore even = 1 := by
  have h : ∀ g, (usageShare even g).toReal = 2⁻¹ := by
    intro g
    fin_cases g <;> simp [even, usageShare, PMF.normalize_apply, tsum_fintype, Fin.sum_univ_two,
      one_add_one_eq_two]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [generalityScore, InformationTheory.shannonEntropy, Fin.sum_univ_two, h, h]
  simp only [Real.negMulLog, Real.log_inv]
  field_simp
  ring

end DomainsTest.Biology.Omics.ExpressionProgramGenerality
