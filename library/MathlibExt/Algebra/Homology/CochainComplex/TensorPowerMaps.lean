/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.BinaryTensorPower

/-!
# Cochain tensor-power objects and maps

Finite left-associated powers begin at the cochain tensor unit and append the
original complex on the right. The objects and maps use the existing binary
power functor, retaining the cochain tensor-power interface before monoidal
coherence is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R]
  [∀ (X Y : GradedObject ℤ (ModuleCat.{u} R)), GradedObject.HasTensor X Y]

/-- The objects of the existing chosen-unit binary power functor. -/
abbrev tensorPowObj (X : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  (binaryTensorPower (R := R) n).obj X

/-- The maps of the existing binary power functor. -/
abbrev tensorPowMap {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y) (n : ℕ) :
    tensorPowObj X n ⟶ tensorPowObj Y n :=
  (binaryTensorPower (R := R) n).map f

@[simp]
theorem tensorPowObj_zero (X : CochainComplex (ModuleCat.{u} R) ℤ) :
    tensorPowObj X 0 =
      HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ) := rfl

@[simp]
theorem tensorPowObj_succ (X : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    tensorPowObj X (n + 1) = HomologicalComplex.tensorObj (tensorPowObj X n) X := rfl

@[simp]
theorem tensorPowMap_zero {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y) :
    tensorPowMap f 0 = 𝟙 _ := rfl

/-- The native successor equation retains the ordered two-factor tensor map. -/
@[simp]
theorem tensorPowMap_succ {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : X ⟶ Y) (n : ℕ) :
    tensorPowMap f (n + 1) = HomologicalComplex.tensorHom (tensorPowMap f n) f :=
  binaryTensorPower_map_succ f n

@[simp]
theorem tensorPowMap_id (X : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    tensorPowMap (𝟙 X) n = 𝟙 _ :=
  (binaryTensorPower (R := R) n).map_id X

theorem tensorPowMap_comp {X Y Z : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    tensorPowMap (f ≫ g) n = tensorPowMap f n ≫ tensorPowMap g n :=
  (binaryTensorPower (R := R) n).map_comp f g

end CochainComplex

end
