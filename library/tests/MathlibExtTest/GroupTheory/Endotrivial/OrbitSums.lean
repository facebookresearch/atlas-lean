/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.OrbitSums

-- For a p-group acting on itself the fixed point condition can be vacuous.
example {G k : Type} [Group G] [Fintype G] [Nontrivial G] {p : ℕ} [Fact p.Prime]
    [Field k] [CharP k p] (hp : IsPGroup p G) (c : k) : ∑ _ : G, c = 0 := by
  rw [Endotrivial.sum_fixed_value hp (fun _ : G => c) 0 (fun _ _ => rfl), mul_zero]
  intro x hx
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  exact (ha (mul_right_cancel ((hx a).trans (one_mul x).symm))).elim

-- Constant functions on the regular orbit are sums of translates.
example {G : Type} [Group G] [Fintype G] : ∃ b : G → ℕ, ∀ x, ∑ g : G, b (g * x) = 1 :=
  Endotrivial.sum_translates (G := G) (fun _ : G => 1) (fun _ _ => rfl)
    fun x _ hg h => (hg (mul_right_cancel (h.trans (one_mul x).symm))).elim
