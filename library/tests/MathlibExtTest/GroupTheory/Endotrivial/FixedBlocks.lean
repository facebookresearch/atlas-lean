/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.FixedBlocks

-- Constant weights give normalized entries on all nontrivial fixed blocks.
example {G X k : Type} [Group G] [Finite G] [MulAction G X] [Field k] [Fintype X] {p : ℕ}
    [Fact p.Prime] [CharP k p] {S : Subgroup G} (hs : IsPGroup p S) (hn : S ≠ ⊥)
    (hx : (Fintype.card X : k) ≠ 0) (i : X) (hi : i ∈ MulAction.fixedPoints S X) :
    ∃ B : Matrix X X k, B * B = B ∧ B i i = (Fintype.card X : k)⁻¹ := by
  obtain ⟨B, _, e, h⟩ := Endotrivial.fixed_projector hs hx (1 : G →* kˣ)
    (Matrix.of fun _ _ => 1) (by intros _ _ _; rfl)
    (fun _ _ _ _ _ _ _ _ _ => one_mul _) (fun _ _ => ⟨1, rfl⟩)
  exact ⟨B, e, (h S le_rfl hn i i hi hi).trans (mul_one _)⟩
