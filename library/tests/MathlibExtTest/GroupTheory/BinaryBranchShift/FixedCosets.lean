/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.FixedCosets

/-! For an automorphism of fourth power one on the binary group, a proper invariant subgroup
of finite index gives a second fixed coset. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example (s : MulAut Γ) (hs : Fourth s) (B : Subgroup Γ) [B.FiniteIndex]
    (hB : ∀ x, s x ∈ B ↔ x ∈ B) (hn : B ≠ ⊤) :
    ∃ x, x ∉ B ∧ x⁻¹ * s x ∈ B := by
  by_contra! h
  have he : Isolated s B := ⟨hB, fun x hx => by_contra fun hu => h x hu hx⟩
  exact hn (he.top hs torsion)
