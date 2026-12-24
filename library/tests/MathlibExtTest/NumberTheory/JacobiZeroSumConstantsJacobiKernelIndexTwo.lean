/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiKernelIndexTwo
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol

open MetaMathlibExt

-- Modulo 45, the subgroup has index two and distinguishes the residues 4 and 2.
example :
    ∃ H : Subgroup (ZMod 45)ˣ, H.index = 2 ∧
      ZMod.unitOfCoprime 4 (by decide) ∈ H ∧ ZMod.unitOfCoprime 2 (by decide) ∉ H := by
  obtain ⟨H, hmem, hindex⟩ := (jacobi_kernel_index_two 45 (by decide)).1 (by norm_num)
  refine ⟨H, hindex, (hmem _).mpr ?_, fun h ↦ ?_⟩
  · rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (by decide : 4 < 45)]
    norm_num
  · have hj := (hmem _).mp h
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (by decide : 2 < 45)] at hj
    norm_num at hj

-- For the square modulus 225, the symbol is one on every unit.
example (u : (ZMod 225)ˣ) : jacobiSym (u : ZMod 225).val 225 = 1 :=
  (jacobi_kernel_index_two 225 (by decide)).2 (by norm_num) u
