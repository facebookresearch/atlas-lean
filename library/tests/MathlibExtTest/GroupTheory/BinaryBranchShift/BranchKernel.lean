/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.BranchKernel

/-! Both one-sided copies and a nontrivial element. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example : seed ≠ 1 := by
  intro h
  have ht := seed_sections.2.1
  rw [h, sec_one] at ht
  have he := congrArg (fun g => root g false) ht
  simp [Letter.pass] at he

example (i : Bool) : ∃ g ∈ branch, root g false = false ∧
    sec g i = seed ∧ sec g (!i) = 1 :=
  branch_copy seed_mem i

example : branch.index ≠ 0 := Subgroup.finiteIndex_iff.mp inferInstance
