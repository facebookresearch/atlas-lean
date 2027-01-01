/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakChart
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CentralQuotient

/-!
# An explicit homomorphic lift of the center of `P / Z(P)` into the derived group
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Subgroup hiding commutator
open Key (PQ toPQ)
open scoped commutatorElement

/-- Embed the additive field along the third short coordinate in `P`. -/
def secondCenterLift : C →* P where
  toFun k := ⟨0, 0, k.toAdd, 0⟩
  map_one' := rfl
  map_mul' x y := by
    change (⟨0, 0, x.toAdd + y.toAdd, 0⟩ : P) = product ⟨0, 0, x.toAdd, 0⟩ ⟨0, 0, y.toAdd, 0⟩
    ext <;> simp [product, bump]

private theorem line_derived (k : C) : secondCenterLift k ∈ _root_.commutator P := by
  rw [← ab_kernel]; rfl

/-- The third short-coordinate line becomes central after quotienting `P` by its center. -/
theorem line_center (k : C) : toPQ (secondCenterLift k) ∈ center PQ := by
  apply mem_center_iff.mpr
  intro x; obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [← map_mul, ← map_mul]; apply Key.CentralQuotient.coset_eq.mpr
  change (product y (secondCenterLift k)).b = (product (secondCenterLift k) y).b ∧
    (product y (secondCenterLift k)).d = (product (secondCenterLift k) y).d ∧
    (product y (secondCenterLift k)).e = (product (secondCenterLift k) y).e ∧
      red (product y (secondCenterLift k)).t = red (product (secondCenterLift k) y).t
  simp [product, secondCenterLift, add_comm]

/-- Parametrize the center of `PQ` by reducing the third short coordinate of `P`. -/
def j : C →* center PQ := (toPQ.comp secondCenterLift).codRestrict (center PQ) line_center

/-- The third short coordinate gives each element of the center of `PQ` exactly once. -/
theorem j_bijective : Function.Bijective j := by
  constructor
  · intro x y h
    exact Multiplicative.toAdd.injective (Key.CentralQuotient.coset_eq.mp
      (congrArg Subtype.val h)).2.2.1
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
    have h₂ : y ∈ upperCentralSeries P 2 := by
      apply mem_upperCentralSeries_succ_iff.mpr
      intro v; rw [upperCentralSeries_one]; apply (QuotientGroup.eq_one_iff _).mp
      change toPQ ⁅y, v⁆ = 1; rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (mem_center_iff.mp hx _).symm
    obtain ⟨h₁, hd, ht⟩ := second_coords h₂
    exact ⟨Multiplicative.ofAdd y.e, Subtype.ext (Key.CentralQuotient.coset_eq.mpr
      ⟨h₁.symm, hd.symm, rfl, ht.symm⟩)⟩

/-- Lift the center of `PQ` homomorphically along the third short coordinate of `P`. -/
noncomputable def liftCentral : center PQ →* P :=
    secondCenterLift.comp (MulEquiv.ofBijective j j_bijective).symm.toMonoidHom

/-- Projection onto `PQ` sends a lifted central element back to the original element. -/
theorem liftCentral_spec (z : center PQ) : toPQ (liftCentral z) = z.val :=
  congrArg Subtype.val ((MulEquiv.ofBijective j j_bijective).apply_symm_apply z)

/-- The lift of the center of `PQ` takes values in the derived subgroup of `P`. -/
theorem liftCentral_derived (z : center PQ) : liftCentral z ∈ _root_.commutator P := line_derived _

end HeinekenWitness.Remak
