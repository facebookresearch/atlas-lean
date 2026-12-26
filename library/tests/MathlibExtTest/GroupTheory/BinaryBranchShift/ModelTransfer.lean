/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.ModelTransfer

/-! Test transfer to the model given by the direct square. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example (s : MulAut (Γ × Γ)) (h : Fourth s) (B : Subgroup (Γ × Γ)) (hb : Isolated s B)
    (hp : IsPGroup 2 (Γ × Γ)) : B = ⊤ :=
  hb.of_model h hp model_square

example : ∃ t : MulAut branch, Fourth t ∧ ∀ x, branch.subtype (t x) = x :=
  Fourth.restrict (s := (1 : MulAut Γ)) (fun _ => rfl) _ branch.subtype_injective
    (fun x => ⟨x, rfl⟩)
