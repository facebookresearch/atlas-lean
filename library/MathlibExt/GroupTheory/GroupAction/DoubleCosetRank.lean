/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Order.Setoid.Basic

/-!
# Double cosets and permutation rank

The double cosets of a point stabilizer in a transitive action parametrize its orbits.
On a set with at least two points, rank two is equivalent to double transitivity.
-/

namespace MulAction

open SubMulAction

variable (G : Type*) [Group G] {X : Type*} [MulAction G X] [IsPretransitive G X]

private theorem stabilizer_orbit_count_eq_two_iff [Nontrivial X] (a : X) :
    Nat.card (orbitRel.Quotient (stabilizer G a) X) = 2 ↔ IsMultiplyPretransitive G X 2 := by
  let q := Quotient.mk (orbitRel (stabilizer G a) X)
  have same (x y : X) : q x = q y ↔ ∃ h : stabilizer G a, h • y = x :=
    Quotient.eq.trans (orbitRel_apply.trans mem_orbit_iff)
  have outside (x : X) : q x ≠ q a ↔ x ≠ a := by
    refine ⟨fun h e ↦ h (congrArg q e), fun h e ↦ ?_⟩
    obtain ⟨u, hu⟩ := (same x a).mp e
    exact h (hu.symm.trans (mem_stabilizer_iff.mp u.property))
  rw [Nat.card_eq_two_iff' (q a), ofStabilizer.isMultiplyPretransitive (a := a) (n := 1),
    is_one_pretransitive_iff]
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    have eq : q y = q x := h.unique ((outside y).mpr y.property) ((outside x).mpr x.property)
    obtain ⟨u, hu⟩ := (same y x).mp eq
    exact ⟨u, Subtype.ext hu⟩
  · intro h
    obtain ⟨b, hb⟩ := exists_ne a
    refine ⟨q b, (outside b).mpr hb, ?_⟩
    rintro ⟨x⟩ hx
    obtain ⟨u, hu⟩ := h.exists_smul_eq (⟨b, hb⟩ : ofStabilizer G a) ⟨x, (outside x).mp hx⟩
    exact (same x b).mpr ⟨u, congrArg Subtype.val hu⟩

/-- Let `G` act transitively on a set `X` with at least two elements. For `a` in `X` and
`H` its stabilizer, the map sending the double coset `H g H` to the `H`-orbit of `g • a` is
a bijection. There are exactly two double cosets if and only if `G` acts transitively on
ordered pairs of distinct points of `X`.

Source: J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
Springer, 1996, ISBN 978-0-387-94599-6. -/
public theorem stabilizer_doubleCoset_rank [Nontrivial X] (a : X) :
    let H := stabilizer G a
    (∃ e : DoubleCoset.Quotient (H : Set G) H ≃ orbitRel.Quotient H X,
      ∀ g : G, e (DoubleCoset.mk H H g) = Quotient.mk (orbitRel H X) (g • a)) ∧
    (Nat.card (DoubleCoset.Quotient (H : Set G) H) = 2 ↔ IsMultiplyPretransitive G X 2) := by
  intro H
  let f : G → orbitRel.Quotient H X := fun g ↦ Quotient.mk (orbitRel H X) (g • a)
  have onto : Function.Surjective f := Quotient.mk_surjective.comp (surjective_smul G a)
  have rel (g t : G) : DoubleCoset.setoid (H : Set G) H g t ↔ Setoid.ker f g t := by
    change DoubleCoset.setoid (H : Set G) H g t ↔ f g = f t
    rw [DoubleCoset.rel_iff, eq_comm (a := f g)]
    unfold f
    rw [Quotient.eq, orbitRel_apply, mem_orbit_iff]
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨⟨h, hh⟩, by rw [mul_smul, mem_stabilizer_iff.mp hk, mul_smul, Subgroup.mk_smul]⟩
    · rintro ⟨h, hh⟩
      -- The second factor is forced once the left factor has been chosen.
      refine ⟨h, h.property, (h.val * g)⁻¹ * t, mem_stabilizer_iff.mpr ?_,
        (mul_inv_cancel_left _ _).symm⟩
      rw [mul_smul, inv_smul_eq_iff, mul_smul]
      exact hh.symm
  let e := (Quotient.congrRight rel).trans (Setoid.quotientKerEquivOfSurjective f onto)
  exact ⟨⟨e, fun _ ↦ rfl⟩, (Nat.card_congr e) ▸ stabilizer_orbit_count_eq_two_iff G a⟩

end MulAction
