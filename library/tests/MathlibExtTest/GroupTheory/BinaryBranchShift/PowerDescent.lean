/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.PowerDescent

/-! Apply the two elementwise criteria without an index assumption. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example (s : MulAut Γ) (h : Fourth s) (B : Subgroup Γ) (hb : Isolated s B)
    (x : Γ) (hx : Commute x (s x) ∨ s (s x) = x) : x ∈ B :=
  hx.elim (hb.commuting torsion h) (hb.square torsion)

example (s : MulAut branch) (h : Fourth s) (B : Subgroup branch)
    (hb : Isolated s B) : B = ⊤ := hb.binary h
