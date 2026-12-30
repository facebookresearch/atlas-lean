/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.SectionIndex

/-! Independent copies of the branching element. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example : ∃ g : fixers, g.val ∈ branch ∧ pair g = (seed, seed) :=
  combine (branch_copy seed_mem false) (branch_copy seed_mem true)

example : (⁅branch, branch⁆).FiniteIndex := derived_index branch
example (i : Bool) : (child branch i).FiniteIndex := inferInstance
