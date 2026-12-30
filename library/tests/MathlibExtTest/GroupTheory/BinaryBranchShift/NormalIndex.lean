/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.NormalIndex

/-! A normal subgroup containing `gen a` has finite index, and the branching subgroup is
infinite. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example (N : Subgroup Γ) [N.Normal] (ha : gen a ∈ N) : N.FiniteIndex := by
  apply normal_index ha
  intro h
  have he := congrArg (fun g => root g false) h
  simp [pass] at he

example : Infinite branch := by
  by_contra ho
  have hl : Finite branch := not_infinite_iff_finite.mp ho
  have h := (Subgroup.finite_iff_finite_and_finiteIndex (H := branch)).mpr ⟨hl, inferInstance⟩
  exact not_finite Γ
