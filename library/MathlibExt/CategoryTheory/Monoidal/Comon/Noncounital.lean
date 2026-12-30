/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import MathlibExt.CategoryTheory.Monoidal.Comon.ReducedNaturality

/-!
# Noncounital coassociative comonoids through native endofunctor coalgebras

The tensor-square endofunctor sends X to X⊗X and f to f⊗f. Its native coalgebra
category supplies carrier, coproduct and morphism-compatibility data. Selecting
the coassociative objects gives the noncounital comonoid category without a new
coalgebra record. Reduction of a genuinely coaugmented comonoid lands in it.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v

namespace CategoryTheory.ComonObj

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The tensor-square endofunctor is the native diagonal followed by tensor. -/
def tensorSquare : C ⥤ C := Functor.diag C ⋙ MonoidalCategory.tensor C

/-- The property of a native tensor-square coalgebra that its coproduct is coassociative. -/
def coassociativeObjects : ObjectProperty (Endofunctor.Coalgebra (tensorSquare C)) :=
  fun A => A.str ≫ A.V ◁ A.str = A.str ≫ A.str ▷ A.V ≫ (α_ A.V A.V A.V).hom

/-- Noncounital comonoids are the coassociative full subcategory of native
tensor-square coalgebras. Native carrier and morphism encodings are reused. -/
abbrev Noncounital := (coassociativeObjects C).FullSubcategory

namespace Noncounital

variable {C}

/-- The native carrier of a noncounital comonoid. -/
abbrev carrier (A : Noncounital C) : C := A.obj.V

/-- The actual native coproduct of a noncounital comonoid. -/
abbrev comul (A : Noncounital C) : carrier A ⟶ carrier A ⊗ carrier A := A.obj.str

/-- The actual coassociativity equation selected by the full-subcategory property. -/
theorem coassoc (A : Noncounital C) :
    comul A ≫ carrier A ◁ comul A =
      comul A ≫ comul A ▷ carrier A ≫ (α_ (carrier A) (carrier A) (carrier A)).hom :=
  A.property

/-- The underlying native morphism of a noncounital comonoid map. -/
abbrev map {A B : Noncounital C} (f : A ⟶ B) : carrier A ⟶ carrier B := f.hom.f

/-- Native endofunctor-coalgebra compatibility is the coproduct map equation. -/
@[reassoc (attr := simp)]
theorem map_comul {A B : Noncounital C} (f : A ⟶ B) :
    comul A ≫ (map f ⊗ₘ map f) = map f ≫ comul B := f.hom.h

end Noncounital

namespace Reduction

variable {C} [Preadditive C] [MonoidalPreadditive C] [HasKernels C]

attribute [local instance] ComonObj.instTensorUnit

/-- The derived reduced coproduct defines an actual noncounital comonoid. -/
def toNoncounital (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) [IsComonHom η] :
    Noncounital C :=
  ⟨{ V := reduced X, str := comul X η }, comul_assoc X η⟩

/-- The actual reduced kernel map gives the corresponding native
noncounital-comonoid map, using the proved reduced naturality equation. -/
def mapNoncounital {X Y : C} [ComonObj X] [ComonObj Y]
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) [IsComonHom η] [IsComonHom η']
    (f : X ⟶ Y) [IsComonHom f] (hη : η ≫ f = η') :
    toNoncounital X η ⟶ toNoncounital Y η' :=
  ObjectProperty.homMk
    { f := map f
      h := (comul_naturality η η' f hη).symm }

end Reduction

end CategoryTheory.ComonObj
