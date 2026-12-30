/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.RigidSupport

/-! A branch subgroup supplies elements below either child.
A root swap must fail to commute with some such element. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example (i : Bool) : ∃ x ∈ branch, Supported x [i] ∧ ¬ Commute (gen a) x := by
  obtain ⟨x, hx, hs, hn⟩ := exists_rigid branch [i]
  refine ⟨x, hx, hs, fun hc => ?_⟩
  have h := fixes_of_commute hs hn hc
  cases i <;> simp [act_cons, pass] at h

example (K : Subgroup Γ) (h : ∀ i g, Supported g [i] → g ∈ K) : K.FiniteIndex := by
  apply index_of_rigids ⊤ K 1
  rintro (_ | ⟨i, _ | ⟨j, t⟩⟩) hv g _ hs
  · simp at hv
  · exact h i _ hs
  · simp at hv
