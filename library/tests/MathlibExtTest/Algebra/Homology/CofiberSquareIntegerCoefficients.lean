/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.CofiberSquareMatrixControls
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Integer coefficient loss in a nonabelian matrix category

The native integer cast induces an additive matrix functor to coefficients
modulo two. It kills scalar two while retaining a nonzero target identity.
This proves that the original monic and epic map is not invertible. The same
coefficient functor kills the original nonzero cofiber square map, while its
native coefficient comparison remains an isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.CofiberSquareIntegerCoefficients

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.CofiberSquare
open CofiberSquareMatrixControls

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
attribute [local instance] mappedCofiberData

/-- The native scalar ring for coefficients modulo two. -/
abbrev Scalar := (ZMod 2)ᵐᵒᵖ

/-- The native target matrix category. -/
abbrev D := Mat_ (SingleObj Scalar)

/-- The original integer cast induces the native one-object functor. -/
def scalarFunctor : SingleObj ℤᵐᵒᵖ ⥤ SingleObj Scalar :=
  (RingHom.op (Int.castRingHom (ZMod 2))).toMonoidHom.toFunctor

/-- The one-object functor is additive by the actual ring-map addition law. -/
instance scalarFunctor_additive : scalarFunctor.Additive where
  map_add {X Y f g} := by
    change (RingHom.op (Int.castRingHom (ZMod 2))) (f + g) =
      (RingHom.op (Int.castRingHom (ZMod 2))) f + (RingHom.op (Int.castRingHom (ZMod 2))) g
    exact (RingHom.op (Int.castRingHom (ZMod 2))).map_add f g

/-- The actual additive integer matrix coefficient functor. -/
def coefficient : C ⥤ D := scalarFunctor.mapMat_

/-- Matrix coefficients preserve the entrywise additive structure. -/
instance coefficient_additive : coefficient.Additive where
  map_add {X Y f g} := by
    apply Mat_.hom_ext
    intro i j
    change scalarFunctor.map (f i j + g i j) =
      scalarFunctor.map (f i j) + scalarFunctor.map (g i j)
    exact scalarFunctor.map_add (f := f i j) (g := g i j)

/-- Every scalar-two target matrix morphism is zero. -/
theorem target_two_smul {M N : D} (f : M ⟶ N) : (2 : ℤ) • f = 0 := by
  rw [two_smul]
  apply Mat_.hom_ext
  intro i j
  change f i j + f i j = 0
  rw [← two_mul, show (2 : Scalar) = 0 from by decide, zero_mul]

/-- The native coefficient functor kills scalar two on every source object. -/
theorem mapped_two_identity (M : C) : coefficient.map ((2 : ℤ) • 𝟙 M) = 0 := by
  rw [Functor.map_zsmul, Functor.map_id]
  exact target_two_smul _

/-- The original rank-one scalar-two map has its computed zero coefficient image. -/
theorem mapped_two : coefficient.map two = 0 := by
  simpa only [two] using mapped_two_identity Z

/-- The actual target rank-one identity is nonzero. -/
theorem mapped_identity_nonzero : (𝟙 (coefficient.obj Z)) ≠ 0 := by
  intro h
  have he := congrArg (fun f : coefficient.obj Z ⟶ coefficient.obj Z =>
    f PUnit.unit PUnit.unit) h
  change (1 : Scalar) = 0 at he
  exact (by decide : (1 : Scalar) ≠ 0) he

/-- Scalar two is not invertible, since its image is zero on a nonzero object. -/
theorem two_not_isIso : ¬ IsIso two := by
  intro h
  letI := h
  have hm : IsIso (coefficient.map two) := inferInstance
  rw [mapped_two] at hm
  letI := hm
  have hz := (IsIso.hom_inv_id (0 : coefficient.obj Z ⟶ coefficient.obj Z)).symm
  have he : (𝟙 (coefficient.obj Z)) = 0 := by
    simpa only [Limits.zero_comp] using hz
  exact mapped_identity_nonzero he

/-- The native integer matrix category is not balanced. -/
theorem nonbalanced : ¬ Nonempty (Balanced C) := by
  rintro ⟨h⟩
  letI := h
  exact two_not_isIso (inferInstance : IsIso two)

/-- The native integer matrix category has no Abelian structure. -/
theorem nonabelian : ¬ Nonempty (Abelian C) := by
  rintro ⟨h⟩
  letI := h
  exact nonbalanced ⟨inferInstance⟩

/-- The same coefficient functor kills the nonzero original cofiber square map. -/
theorem coefficient_squareTwoMap_zero :
    (coefficient.mapHomologicalComplex (.down ℤ)).map squareTwoMap = 0 := by
  rw [squareTwoMap_eq_scalar]
  ext j
  change coefficient.map ((2 : ℤ) • 𝟙 ((homotopyCofiber φ).X j)) = 0
  exact mapped_two_identity _

/-- The mapped-arrow cofiber square has the same computed zero value. -/
theorem coefficient_native_squareTwo_zero : mappedSquare coefficient φ φ squareTwo = 0 := by
  rw [mappedSquare_eq_conjugate]
  change (coefficientIso coefficient φ).inv ≫
      (coefficient.mapHomologicalComplex (.down ℤ)).map squareTwoMap ≫
        (coefficientIso coefficient φ).hom = 0
  rw [coefficient_squareTwoMap_zero]
  simp only [Limits.comp_zero, Limits.zero_comp]

/-- Nonabelian source data and loss of the original map coexist with the actual native chart. -/
theorem native_iso_and_map_loss :
    Nonempty ((coefficient.mapHomologicalComplex (.down ℤ)).obj (homotopyCofiber φ) ≅
      mappedCofiber coefficient φ) ∧ ¬ Nonempty (Abelian C) ∧
      squareTwoMap ≠ 0 ∧ (coefficient.mapHomologicalComplex (.down ℤ)).map squareTwoMap = 0 ∧
        mappedSquare coefficient φ φ squareTwo = 0 :=
  ⟨⟨coefficientIso coefficient φ⟩, nonabelian, squareTwoMap_nonzero,
    coefficient_squareTwoMap_zero, coefficient_native_squareTwo_zero⟩

/-- The original scalar-two natural transformation on identity coefficients. -/
def identityTwo : 𝟭 C ⟶ 𝟭 C where
  app M := (2 : ℤ) • 𝟙 M
  naturality M N f := by
    change f ≫ ((2 : ℤ) • 𝟙 N) = ((2 : ℤ) • 𝟙 M) ≫ f
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]

/-- Its coefficient arrow square is the actual scalar-two square. -/
theorem identityTwo_square : coefficientSquare identityTwo φ =
    (2 : ℤ) • 𝟙 (Arrow.mk (((𝟭 C).mapHomologicalComplex (.down ℤ)).map φ)) := by
  apply Arrow.hom_ext
  · ext j
    rfl
  · ext j
    rfl

/-- The native coefficient-transformation map is the original scalar-two map. -/
theorem identityTwo_map_scalar : transformationMap identityTwo φ =
    (2 : ℤ) • 𝟙 (mappedCofiber (𝟭 C) φ) := by
  unfold transformationMap
  rw [identityTwo_square, mapSquare_zsmul, mapSquare_id]

/-- Its actual native target-coordinate value is the original integer scalar two. -/
theorem identityTwo_target_readout :
    (mappedInrX (𝟭 C) φ 0 ≫ (transformationMap identityTwo φ).f 0) ≫
      mappedSndX (𝟭 C) φ 0 = two := by
  rw [mappedInrX_transformationMap]
  change (((2 : ℤ) • 𝟙 Z) ≫ mappedInrX (𝟭 C) φ 0) ≫ mappedSndX (𝟭 C) φ 0 = two
  rw [Category.assoc, homotopyCofiber.inrX_sndX, Category.comp_id]
  rfl

/-- The original coefficient-transformation cofiber map is nonzero. -/
theorem identityTwo_map_nonzero : transformationMap identityTwo φ ≠ 0 := by
  intro h
  have he := congrArg (fun f : mappedCofiber (𝟭 C) φ ⟶ mappedCofiber (𝟭 C) φ =>
    (mappedInrX (𝟭 C) φ 0 ≫ f.f 0) ≫ mappedSndX (𝟭 C) φ 0) h
  rw [identityTwo_target_readout] at he
  have ht : two = 0 := by simpa only [Limits.comp_zero, Limits.zero_comp] using he
  exact two_nonzero ht

/-- Reduction modulo two kills that same original transformation map. -/
theorem coefficient_identityTwo_zero :
    (coefficient.mapHomologicalComplex (.down ℤ)).map (transformationMap identityTwo φ) = 0 := by
  rw [identityTwo_map_scalar]
  ext j
  change coefficient.map ((2 : ℤ) • 𝟙 ((mappedCofiber (𝟭 C) φ).X j)) = 0
  exact mapped_two_identity _

/-- The native transformation law retains the same nonzero original map before reduction. -/
theorem identityTwo_chart_characteristic :
    (NatTrans.mapHomologicalComplex identityTwo (.down ℤ)).app (homotopyCofiber φ) ≫
        (coefficientIso (𝟭 C) φ).hom =
      (coefficientIso (𝟭 C) φ).hom ≫ transformationMap identityTwo φ :=
  coefficient_transformation identityTwo φ

/-- The intermediate native matrix category for coefficients modulo four. -/
abbrev D4 := Mat_ (SingleObj ((ZMod 4)ᵐᵒᵖ))

/-- The original integer cast gives the first coefficient functor on scalars. -/
def firstScalarFunctor : SingleObj ℤᵐᵒᵖ ⥤ SingleObj ((ZMod 4)ᵐᵒᵖ) :=
  (RingHom.op (Int.castRingHom (ZMod 4))).toMonoidHom.toFunctor

instance firstScalarFunctor_additive : firstScalarFunctor.Additive where
  map_add {X Y f g} := by
    change (RingHom.op (Int.castRingHom (ZMod 4))) (f + g) =
      (RingHom.op (Int.castRingHom (ZMod 4))) f + (RingHom.op (Int.castRingHom (ZMod 4))) g
    exact (RingHom.op (Int.castRingHom (ZMod 4))).map_add f g

/-- The first actual integer matrix coefficient functor. -/
def firstCoefficient : C ⥤ D4 := firstScalarFunctor.mapMat_

instance firstCoefficient_additive : firstCoefficient.Additive where
  map_add {X Y f g} := by
    apply Mat_.hom_ext
    intro i j
    change firstScalarFunctor.map (f i j + g i j) =
      firstScalarFunctor.map (f i j) + firstScalarFunctor.map (g i j)
    exact firstScalarFunctor.map_add (f := f i j) (g := g i j)

/-- The native divisibility cast gives the second scalar coefficient functor. -/
def secondScalarFunctor : SingleObj ((ZMod 4)ᵐᵒᵖ) ⥤ SingleObj Scalar :=
  (RingHom.op (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))).toMonoidHom.toFunctor

instance secondScalarFunctor_additive : secondScalarFunctor.Additive where
  map_add {X Y f g} := by
    change (RingHom.op (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))) (f + g) =
      (RingHom.op (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))) f +
        (RingHom.op (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))) g
    exact (RingHom.op (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))).map_add f g

/-- The actual second coefficient functor on native matrix objects. -/
def secondCoefficient : D4 ⥤ D := secondScalarFunctor.mapMat_

instance secondCoefficient_additive : secondCoefficient.Additive where
  map_add {X Y f g} := by
    apply Mat_.hom_ext
    intro i j
    change secondScalarFunctor.map (f i j + g i j) =
      secondScalarFunctor.map (f i j) + secondScalarFunctor.map (g i j)
    exact secondScalarFunctor.map_add (f := f i j) (g := g i j)

/-- Scalar two is still nonzero after the first integer reduction. -/
theorem firstCoefficient_two_nonzero : firstCoefficient.map two ≠ 0 := by
  intro h
  have he := congrArg (fun f : firstCoefficient.obj Z ⟶ firstCoefficient.obj Z =>
    f PUnit.unit PUnit.unit) h
  change (2 : (ZMod 4)ᵐᵒᵖ) = 0 at he
  exact (by decide : (2 : (ZMod 4)ᵐᵒᵖ) ≠ 0) he

/-- The intermediate native cofiber square retains that actual scalar-two readout. -/
theorem first_native_readout :
    (mappedInrX firstCoefficient φ 0 ≫ (mappedSquare firstCoefficient φ φ squareTwo).f 0) ≫
      mappedSndX firstCoefficient φ 0 = firstCoefficient.map two := by
  rw [mappedInrX_mappedSquare]
  change (firstCoefficient.map two ≫ mappedInrX firstCoefficient φ 0) ≫
      mappedSndX firstCoefficient φ 0 = firstCoefficient.map two
  rw [Category.assoc, homotopyCofiber.inrX_sndX, Category.comp_id]

/-- The intermediate native cofiber map is nonzero. -/
theorem first_native_nonzero : mappedSquare firstCoefficient φ φ squareTwo ≠ 0 := by
  intro h
  have he := congrArg (fun f : mappedCofiber firstCoefficient φ ⟶
      mappedCofiber firstCoefficient φ =>
    (mappedInrX firstCoefficient φ 0 ≫ f.f 0) ≫ mappedSndX firstCoefficient φ 0) h
  rw [first_native_readout] at he
  have hz : firstCoefficient.map two = 0 := by
    simpa only [Limits.comp_zero, Limits.zero_comp] using he
  exact firstCoefficient_two_nonzero hz

/-- The intermediate native square is the original scalar two on that cofiber. -/
theorem first_native_scalar : mappedSquare firstCoefficient φ φ squareTwo =
    (2 : ℤ) • 𝟙 (mappedCofiber firstCoefficient φ) := by
  change (afterFunctor C (.down ℤ) firstCoefficient).map squareTwo =
    (2 : ℤ) • 𝟙 ((afterFunctor C (.down ℤ) firstCoefficient).obj (Arrow.mk φ))
  rw [squareTwo, Functor.map_zsmul, Functor.map_id]

/-- The second reduction kills scalar two on every intermediate matrix object. -/
theorem second_two_identity (M : D4) : secondCoefficient.map ((2 : ℤ) • 𝟙 M) = 0 := by
  rw [Functor.map_zsmul, Functor.map_id]
  exact target_two_smul _

/-- The actual nonzero intermediate cofiber square disappears after the second reduction. -/
theorem second_native_zero :
    (secondCoefficient.mapHomologicalComplex (.down ℤ)).map
      (mappedSquare firstCoefficient φ φ squareTwo) = 0 := by
  rw [first_native_scalar]
  ext j
  change secondCoefficient.map ((2 : ℤ) • 𝟙 ((mappedCofiber firstCoefficient φ).X j)) = 0
  exact second_two_identity _

/-- The successive native coefficient charts obey the same computed composition law. -/
theorem successive_chart_composition :
    twiceCoefficientMap φ firstCoefficient secondCoefficient ≫
        compositionMap φ firstCoefficient secondCoefficient =
      (compositionComplexIso firstCoefficient secondCoefficient).hom.app (homotopyCofiber φ) ≫
        (coefficientIso (firstCoefficient ⋙ secondCoefficient) φ).hom :=
  coefficient_composition φ firstCoefficient secondCoefficient

/-- Nonzero intermediate values and final loss coexist with the actual composition chart. -/
theorem successive_nonzero_loss_and_chart :
    mappedSquare firstCoefficient φ φ squareTwo ≠ 0 ∧
      (secondCoefficient.mapHomologicalComplex (.down ℤ)).map
        (mappedSquare firstCoefficient φ φ squareTwo) = 0 ∧
      twiceCoefficientMap φ firstCoefficient secondCoefficient ≫
          compositionMap φ firstCoefficient secondCoefficient =
        (compositionComplexIso firstCoefficient secondCoefficient).hom.app (homotopyCofiber φ) ≫
          (coefficientIso (firstCoefficient ⋙ secondCoefficient) φ).hom :=
  ⟨first_native_nonzero, second_native_zero, successive_chart_composition⟩

end MathlibExtTest.CofiberSquareIntegerCoefficients
