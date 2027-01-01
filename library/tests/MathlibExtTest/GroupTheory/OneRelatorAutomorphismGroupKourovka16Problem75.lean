/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OneRelatorAutomorphismGroupKourovka16Problem75
import Mathlib.GroupTheory.Finiteness

/-!
# Tests for one-relator groups as automorphism groups

A group with at most one generator is abelian, so the presentation given by the theorem has at
least two generators. The theorem also gives a finitely generated non-abelian automorphism group.
-/

open MathlibExt.GroupTheory.OneRelatorAutomorphismGroupKourovka16Problem75Wanted

private theorem mul_comm_of_lt_two {n : ℕ} (hn : n < 2) (r : FreeGroup (Fin n))
    (a b : PresentedGroup {r}) : a * b = b * a := by
  have h (x : PresentedGroup {r}) :
      x ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin n → PresentedGroup {r})) :=
    PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top x
  have := Subgroup.isMulCommutative_closure
    (k := Set.range (PresentedGroup.of : Fin n → PresentedGroup {r})) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact absurd (congrArg _ (show i = j by omega)) hij)
  exact congrArg Subtype.val (this.is_comm.comm ⟨a, h a⟩ ⟨b, h b⟩)

example : ∃ n ≥ 2, ∃ (r : FreeGroup (Fin n)) (H : Type) (_ : Group H),
    Nonempty (PresentedGroup {r} ≃* MulAut H) := by
  obtain ⟨n, r, ⟨a, b, hab⟩, H, hH, e⟩ := oneRelatorGroupIsAutomorphismGroup_holds
  exact ⟨n, not_lt.mp fun hn => hab (mul_comm_of_lt_two hn r a b), r, H, hH, e⟩

example : ∃ (H : Type) (_ : Group H), Group.FG (MulAut H) ∧ ∃ f g : MulAut H, f * g ≠ g * f := by
  obtain ⟨n, r, ⟨a, b, hab⟩, H, hH, ⟨e⟩⟩ := oneRelatorGroupIsAutomorphismGroup_holds
  have := Group.fg_of_surjective (PresentedGroup.mk_surjective {r})
  exact ⟨H, hH, Group.fg_of_surjective (f := e.toMonoidHom) e.surjective, e a, e b,
    fun h => hab (e.injective (by simpa using h))⟩
