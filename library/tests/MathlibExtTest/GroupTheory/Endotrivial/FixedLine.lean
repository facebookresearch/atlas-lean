/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.FixedLine

-- For the constant kernel the projected column and row have normalized
-- product at the chosen fixed point.
example {G X k : Type} [Group G] [MulAction G X] [Fintype X] [Field k] {p : ℕ}
    [Fact p.Prime] [CharP k p] {S : Subgroup G} (hs : IsPGroup p S) (hn : S ≠ ⊥)
    (hx : (Fintype.card X : k) ≠ 0) (o : X) (ho : o ∈ MulAction.fixedPoints S X) :
    ∃ u v : X → k, v ⬝ᵥ u = 1 ∧ u o * v o = (Fintype.card X : k)⁻¹ := by
  let W : Matrix X X k := Matrix.of fun _ _ => 1
  let B : Matrix X X k := Matrix.of fun _ _ => (Fintype.card X : k)⁻¹
  have e : B * B = B := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, B, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_inv_cancel_left₀ hx]
  obtain ⟨u, v, _, _, h, _, _, r⟩ := Endotrivial.fixed_line hs hn hx 1 o ho W B
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => one_mul _) (fun _ => rfl)
    (fun _ _ _ => rfl) e (fun _ _ _ _ _ _ _ => (mul_one _).symm)
  exact ⟨u, v, h, (r S le_rfl hn o o ho ho).symm⟩
