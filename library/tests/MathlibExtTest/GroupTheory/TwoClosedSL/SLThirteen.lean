/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoClosedSL.SLThirteen
import Mathlib.GroupTheory.Nilpotent

open MathlibExt.GroupTheory.TwoClosedSL Subgroup
open scoped MatrixGroups

local notation "S" => SL(2, ZMod 13)

-- Check the witness without assuming anything about total closure.
example : Finite S ∧ ¬Group.IsSolvable S ∧ ∃ N : Subgroup S,
    N.Normal ∧ Group.IsNilpotent N ∧ N ≠ ⊥ := by
  refine ⟨inferInstance, not_solvable, zpowers (-1), ?_, CommGroup.isNilpotent, ?_⟩
  · exact normal_of_le_center (zpowers_le.mpr neg_one_mem_center)
  · exact mt zpowers_eq_bot.mp neg_one_ne

example {Ω : Type} [MulAction S Ω] (x : Ω) (hx : (-1 : S) • x ≠ x) :
    ¬2 ∣ Nat.card (MulAction.stabilizer S x) :=
  fun h => hx (MulAction.mem_stabilizer_iff.mp (neg_one_mem_of_two_dvd h))
