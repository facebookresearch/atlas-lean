/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.Logic.GBIAlgebra
import Mathlib.Order.PropInstances

/-!
# Tests for GBI-algebras

The laws are usable in any GBI-algebra, and propositions under conjunction, `True` and
implication form one.
-/

namespace GBIAlgebraTest

open MathlibExt MathlibExt.ActionLogic

section Laws

variable {A : Type*} [GBIAlgebra A]

/-- Multiplying by `x` on the left undoes the left division by `x`. -/
example (x z : A) : x * Residuation.under x z ≤ z :=
  (Residuation.under_iff x (Residuation.under x z) z).2 le_rfl

/-- Multiplying by `y` on the right undoes the right division by `y`. -/
example (y z : A) : Residuation.over z y * y ≤ z :=
  (Residuation.over_iff (Residuation.over z y) y z).2 le_rfl

/-- The two divisions describe the same products. -/
example (x y z : A) : y ≤ Residuation.under x z ↔ x ≤ Residuation.over z y :=
  (Residuation.under_iff x y z).symm.trans (Residuation.over_iff x y z)

/-- The unit is a unit on both sides. -/
example (x : A) : 1 * x = x ∧ x * 1 = x :=
  ⟨one_mul x, mul_one x⟩

/-- The Heyting implication is the division of the meet. -/
example (x y z : A) : x ≤ y ⇨ z ↔ x ⊓ y ≤ z :=
  le_himp_iff

end Laws

/-- Propositions under conjunction, `True` and implication. -/
example : GBIAlgebra Prop where
  __ := (inferInstance : HeytingAlgebra Prop)
  mul p q := p ∧ q
  one := True
  mul_assoc _ _ _ := propext and_assoc
  one_mul p := true_and p
  mul_one p := and_true p
  under p r := p → r
  over r q := q → r
  under_iff _ _ _ := ⟨fun h hq hp => h ⟨hp, hq⟩, fun h hpq => h hpq.2 hpq.1⟩
  over_iff _ _ _ := ⟨fun h hp hq => h ⟨hp, hq⟩, fun h hpq => h hpq.1 hpq.2⟩

end GBIAlgebraTest
