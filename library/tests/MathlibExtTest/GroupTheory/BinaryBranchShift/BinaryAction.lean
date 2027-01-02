/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.BinaryAction

/-! A nontrivial directed generator and the two sections of a product. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example : gen d ≠ 1 := by
  intro h
  have hv := congrArg (fun g => act g [true, false, false]) h
  rw [act_gen, act_one] at hv
  contradiction

example : sec (eval [a, b, a, b]) false = gen c * gen a ∧
    sec (eval [a, b, a, b]) true = gen a * gen c := by
  simp [part, pass]

example (g : Γ) : ∃ h : Γ, root h true = true ∧ sec h true = g := by
  obtain ⟨h, hh, he⟩ := sec_surjective true g
  exact ⟨h, root_fix hh _, he⟩

example : gen d * gen b * gen c = 1 := by rw [klein_table.2.2.1, gen_sq]
