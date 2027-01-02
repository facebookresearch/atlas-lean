/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.SectionMaps

/-! The identity on the full subgroup induces the identity on sections. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example (v : List Bool) : Induced (1 : MulAut (⊤ : Subgroup Γ)) v v 1 := fun _ _ => rfl

example (v : List Bool) : ∃ σ : MulAut Γ, Induced (1 : MulAut (⊤ : Subgroup Γ)) v v σ := by
  have h : FullSection ⊤ v := by
    intro x
    obtain ⟨g, hg, hx⟩ := transport (v := v) rfl x
    exact ⟨g, Subgroup.mem_top _, hg, hx⟩
  exact (matches_of_mem (s := (1 : MulAut (⊤ : Subgroup Γ))) (v := v) (w := v)
    (fun _ => Iff.rfl)).induced h h
