/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.Logic.DisjointiveResiduatedLattice
import Mathlib.Order.PropInstances

/-!
# Tests for disjointive distributive residuated lattices

The laws are usable in any disjointive distributive residuated lattice; propositions under
conjunction, implication and negation form one; and so do propositions under the constant
multiplication with value `False`, which has no unit element.
-/

namespace DisjointiveResiduatedLatticeTest

open MathlibExt MathlibExt.DisjointiveDistribResiduatedLattice

section Laws

variable {A : Type*} [DisjointiveDistribResiduatedLattice A]

/-- Multiplying by `x` on the left undoes the left division by `x`. -/
example (x z : A) : x * leftDiv x z ≤ z :=
  (mul_le_iff_le_leftDiv x (leftDiv x z) z).2 le_rfl

/-- Multiplying by `y` on the right undoes the right division by `y`. -/
example (y z : A) : rightDiv z y * y ≤ z :=
  (mul_le_iff_le_rightDiv (rightDiv z y) y z).2 le_rfl

/-- The two divisions describe the same products. -/
example (x y z : A) : y ≤ leftDiv x z ↔ x ≤ rightDiv z y :=
  (mul_le_iff_le_leftDiv x y z).symm.trans (mul_le_iff_le_rightDiv x y z)

/-- The disjointive equation in the other order. -/
example (x : A) : neg x ⊓ x = ⊥ := by
  rw [inf_comm, inf_neg_self]

/-- The multiplication is associative. -/
example (x y z : A) : x * y * z = x * (y * z) :=
  mul_assoc x y z

end Laws

/-- Propositions under conjunction, implication and negation. -/
example : DisjointiveDistribResiduatedLattice Prop where
  __ := (inferInstance : DistribLattice Prop)
  __ := (inferInstance : BoundedOrder Prop)
  mul p q := p ∧ q
  mul_assoc _ _ _ := propext and_assoc
  leftDiv p r := p → r
  rightDiv r q := q → r
  neg p := ¬p
  mul_le_iff_le_leftDiv _ _ _ := ⟨fun h hq hp => h ⟨hp, hq⟩, fun h hpq => h hpq.2 hpq.1⟩
  mul_le_iff_le_rightDiv _ _ _ := ⟨fun h hp hq => h ⟨hp, hq⟩, fun h hpq => h hpq.1 hpq.2⟩
  inf_neg_self _ := propext ⟨fun h => h.2 h.1, False.elim⟩

/-- Propositions under the constant multiplication with value `False`, with both divisions
constantly `True`. -/
example : DisjointiveDistribResiduatedLattice Prop where
  __ := (inferInstance : DistribLattice Prop)
  __ := (inferInstance : BoundedOrder Prop)
  mul _ _ := False
  mul_assoc _ _ _ := rfl
  leftDiv _ _ := True
  rightDiv _ _ := True
  neg p := ¬p
  mul_le_iff_le_leftDiv _ _ _ := ⟨fun _ _ => trivial, fun _ h => h.elim⟩
  mul_le_iff_le_rightDiv _ _ _ := ⟨fun _ _ => trivial, fun _ h => h.elim⟩
  inf_neg_self _ := propext ⟨fun h => h.2 h.1, False.elim⟩

/-- The constant multiplication with value `False` on propositions has no unit element. -/
example : ¬ ∃ e : Prop, ∀ p : Prop, ((fun _ _ => False) : Prop → Prop → Prop) e p = p :=
  fun ⟨_, h⟩ => (h True).mpr trivial

end DisjointiveResiduatedLatticeTest
