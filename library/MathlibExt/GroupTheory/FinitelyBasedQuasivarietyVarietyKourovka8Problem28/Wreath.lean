/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.Affine
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Abel

/-!
# A wreath product with coherent vector coordinates

The scalar twist uses an arbitrary ordering of the indices. The regular
wreath product lets us keep the vectors related by the affine action without
requiring the twist to respect that action.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.QuasivarietyTests

open Motion
open scoped commutatorElement

attribute [local instance] lampChar

/-- The linear order on lamp configurations induced by the chosen well-ordering. -/
local instance lampOrder : LinearOrder Lamp :=
  IsWellOrder.linearOrder WellOrderingRel

/-- The bilinear form using pairs of zero-label indices in increasing order. -/
def twist (f : Test) : Vec →ₗ[K] Vec →ₗ[K] K :=
  Finsupp.linearCombination K fun i => Finsupp.linearCombination K fun j =>
    if i < j ∧ fold 3 i = 0 ∧ fold 3 j = 0 then f.val (i+j) else 0

/-- The symmetric pairing obtained by adding the two orders of the twist. -/
def pairing (f : Test) : Vec →ₗ[K] Vec →ₗ[K] K := twist f + (twist f).flip

/-- On unit vectors the pairing tests the sum of the indices if both
labels are zero, and vanishes otherwise. -/
theorem pairing_single (f : Test) (i j : Lamp) :
    pairing f (Finsupp.single i 1) (Finsupp.single j 1) =
      if fold 3 i = 0 ∧ fold 3 j = 0 then f.val (i+j) else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [pairing, twist, h, h.not_gt]
  · simp [pairing, twist, CharTwo.add_self_eq_zero, f.zero]
  · simp [pairing, twist, h, h.not_gt, add_comm, and_comm]

/-- A vector with a central scalar, with multiplication depending on the test. -/
@[ext] structure Cell (f : Test) where
  /-- The vector. -/
  v : Vec
  /-- The scalar. -/
  z : K

namespace Cell

variable {f : Test}

/-- Add the two vectors and add `twist f x.v y.v` to the sum of the two scalars. -/
instance instMul : Mul (Cell f) where
  mul x y := ⟨x.v + y.v, x.z + y.z + twist f x.v y.v⟩

/-- The cell with zero vector and zero scalar. -/
instance instOne : One (Cell f) where
  one := ⟨0, 0⟩

/-- Negate the vector and replace the scalar by `-x.z + twist f x.v x.v`. -/
instance instInv : Inv (Cell f) where
  inv x := ⟨-x.v, -x.z + twist f x.v x.v⟩

/-- The vector of a product of cells is the sum of their vectors. -/
@[simp] theorem mul_v (x y : Cell f) : (x*y).v = x.v + y.v := rfl
/-- The identity cell has zero vector. -/
@[simp] theorem one_v : (1 : Cell f).v = 0 := rfl
/-- The vector of the inverse cell is the negative of the original vector. -/
@[simp] theorem inv_v (x : Cell f) : x⁻¹.v = -x.v := rfl

private theorem mul_z (x y : Cell f) : (x*y).z = x.z + y.z + twist f x.v y.v := rfl
private theorem one_z : (1 : Cell f).z = 0 := rfl
private theorem inv_z (x : Cell f) : x⁻¹.z = -x.z + twist f x.v x.v := rfl

/-- The central extension for the ordered bilinear twist. -/
instance instGroup : Group (Cell f) where
  mul_assoc x y z := by
    apply Cell.ext
    · simp [add_assoc]
    · simp only [mul_z, mul_v, map_add, LinearMap.add_apply]
      abel
  one_mul x := by simp [Cell.ext_iff, mul_z, one_z]
  mul_one x := by simp [Cell.ext_iff, mul_z, one_z]
  inv_mul_cancel x := by
    simp only [Cell.ext_iff, mul_v, inv_v, neg_add_cancel, one_v, true_and,
      mul_z, inv_z, one_z, map_neg, LinearMap.neg_apply]
    abel

/-- The commutator is entirely scalar and is independent of the input scalars. -/
theorem comm (x y : Cell f) : ⁅x, y⁆ = ⟨0, pairing f x.v y.v⟩ := by
  rw [commutatorElement_def, mul_assoc (x*y), ← mul_inv_rev, mul_inv_eq_iff_eq_mul]
  apply Cell.ext
  · simp [add_comm]
  · simp only [mul_z, mul_v, pairing, LinearMap.add_apply, LinearMap.flip_apply,
      map_zero, LinearMap.zero_apply, add_zero]
    have h := CharTwo.add_self_eq_zero (twist f y.v x.v)
    calc
      _ = x.z + y.z + twist f x.v y.v + 0 := by rw [add_zero]
      _ = _ := by rw [← h]; abel

end Cell

/-- The subgroup whose vectors are all translates of the vector at the identity.
The scalar coordinates are unrestricted. -/
def coherent (f : Test) : Subgroup (Cell f ≀ᵣ Motion) where
  carrier := {a | ∀ k, (a.left k).v = k⁻¹.move (a.left 1).v}
  one_mem' k := by simp
  mul_mem' {a b} ha hb k := by
    simp only [RegularWreathProduct.mul_left, Pi.mul_apply, Cell.mul_v, mul_one, map_add]
    rw [ha k, hb (a.right⁻¹ * k), hb a.right⁻¹]
    simp [move_mul]
  inv_mem' {a} ha k := by
    simp only [RegularWreathProduct.inv_left, Pi.inv_apply, Cell.inv_v, mul_one, map_neg]
    rw [ha (a.right * k), ha a.right]
    simp [move_mul]

/-- The group for the test `f`. -/
abbrev Trial (f : Test) := ↥(coherent f)

/-- Forget all scalars and read the vector at the identity. -/
def project (f : Test) : Trial f →* Point where
  toFun x := ⟨(x.val.left 1).v, x.val.right⟩
  map_one' := rfl
  map_mul' x y := by
    apply Point.ext
    · change ((x.val * y.val).left 1).v =
        (x.val.left 1).v + x.val.right.move (y.val.left 1).v
      simp only [RegularWreathProduct.mul_left, Pi.mul_apply, Cell.mul_v, mul_one]
      rw [y.property x.val.right⁻¹, inv_inv]
    · rfl

/-- Lift a point by taking zero for every scalar coordinate. -/
def raisePoint (f : Test) (x : Point) : Trial f :=
  ⟨⟨fun k => ⟨k⁻¹.move x.v, 0⟩, x.g⟩, fun k => by simp⟩

/-- The zero-scalar lift is a section of the projection. -/
@[simp] theorem project_raise (f : Test) (x : Point) : project f (raisePoint f x) = x := by
  simp [project, raisePoint]

/-- For two trial elements with trivial affine components, their commutator
has trivial affine component and each coordinate records the transformed pairing. -/
theorem base_comm {f : Test} (x y : Trial f) (hx : (project f x).g = 1)
    (hy : (project f y).g = 1) :
    (⁅x, y⁆ : Trial f).val =
      ⟨fun k => ⟨0, pairing f (k⁻¹.move (project f x).v) (k⁻¹.move (project f y).v)⟩, 1⟩ := by
  change x.val.right = 1 at hx
  change y.val.right = 1 at hy
  apply RegularWreathProduct.ext
  · funext k
    change (⁅x.val, y.val⁆ : Cell f ≀ᵣ Motion).left k = _
    have h : (⁅x.val, y.val⁆ : Cell f ≀ᵣ Motion).left k = ⁅x.val.left k, y.val.left k⁆ := by
      simp [commutatorElement_def, hx, hy]
    rw [h, Cell.comm, x.property k, y.property k]
    rfl
  · change (⁅x.val, y.val⁆ : Cell f ≀ᵣ Motion).right = 1
    simp [commutatorElement_def, hx, hy]

end MathlibExt.GroupTheory.QuasivarietyTests
