/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.GroupTheory.GroupAction.UniformFixedPoints

/-!
# Centralizer of a transitive permutation group

The centralizer of a transitive permutation group on a finite nonempty set acts freely,
and its order divides the size of the set.
-/

namespace Subgroup

/-- **Centralizer of a transitive permutation group.** Let $X$ be a finite nonempty set and
let $H$ be a subgroup of the symmetric group on $X$ acting transitively on $X$. Let $C$ be the
group of all permutations of $X$ that commute with every element of $H$.

Every nonidentity element of $C$ moves every point of $X$. The order $|C|$ divides $|X|$.

Source: John D. Dixon and Brian Mortimer, *Permutation Groups*, Graduate Texts in Mathematics
163, Springer, 1996, ISBN 978-0-387-94599-6. -/
public theorem isCancelSMul_centralizer_and_card_dvd_of_isPretransitive
    {X : Type*} [Finite X] [Nonempty X] (H : Subgroup (Equiv.Perm X))
    [MulAction.IsPretransitive H X] :
    IsCancelSMul (centralizer (H : Set (Equiv.Perm X))) X ∧
      Nat.card (centralizer (H : Set (Equiv.Perm X))) ∣ Nat.card X := by
  let C := centralizer (H : Set (Equiv.Perm X))
  have hfree : IsCancelSMul C X := by
    apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
    intro c x hx
    refine Subtype.ext (Equiv.Perm.ext fun y => ?_)
    -- Commutation transports the fixed point x to every point of its H-orbit.
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq H x y
    change c.val x = x at hx
    change (c.val * h.val) x = h.val x
    rw [← mem_centralizer_iff.mp c.property h.val h.property, Equiv.Perm.mul_apply, hx]
  refine ⟨hfree, ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Finite C := Finite.of_injective (fun c : C => c • x)
    (fun a b => IsCancelSMul.right_cancel a b x)
  have hfixed (c : C) (hc : c ≠ 1) : Nat.card (MulAction.fixedBy X c) = 0 := by
    have : IsEmpty (MulAction.fixedBy X c) :=
      ⟨fun y => hc (IsCancelSMul.eq_one_of_smul (MulAction.mem_fixedBy.mp y.property))⟩
    exact Nat.card_of_isEmpty
  have count := MulAction.card_add_mul_card_sub_one_eq_card_orbits_mul_card C X 0 hfixed
  rw [zero_mul, add_zero] at count
  exact ⟨_, count.trans (Nat.mul_comm _ _)⟩

end Subgroup
