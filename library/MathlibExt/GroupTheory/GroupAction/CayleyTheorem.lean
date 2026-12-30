/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.End

/-! # Cayley's theorem -/

@[expose] public section

namespace Group

/-- **Cayley's theorem.** For any group `G`, left multiplication gives an injective group
homomorphism `f` from `G` to the symmetric group on `G`, with `f a x = a * x` for all `a x : G`.

Source: [J. S. Milne, *Group Theory*
(Chapter 1, Theorem 1.22 and its proof, p. 16)][milne2025gt] (not read; unverified).
-/
theorem exists_injective_mulHom_perm {G : Type*} [Group G] :
    ∃ f : @MulHom G (Equiv.Perm G) _ (Equiv.Perm.permGroup (α := G)).toMul,
      (∀ a x, f a x = a * x) ∧ Function.Injective f :=
  ⟨(MulAction.toPermHom G G).toMulHom, fun _ _ ↦ rfl, MulAction.toPerm_injective⟩

end Group
