/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.FilteredModuleQuotientCoefficients
public import MathlibExt.Algebra.Homology.ShortComplex.SubmoduleFactorNativeConnecting
public import Mathlib.CategoryTheory.Whiskering

/-!
# Native connecting transformations for filtered module diagrams

The actual factor rows of an arbitrary module-valued diagram give a native
positive connecting natural transformation. Filtration-preserving coefficient
transformations commute with it. These are native pointwise connecting maps
and original coefficient squares, not an unbounded derived-functor construction
or a claim about limits of extensions.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR v t uC vC

namespace CategoryTheory.ShortComplex

variable {R : Type uR} [Ring R] [HasDerivedCategory.{t} (ModuleCat.{v} R)]
  {C : Type uC} [Category.{vC} C]
  (A B : C ⥤ ModuleCat.{v} R)
  (P Q : ∀ X : C, Submodule R (A.obj X)) (h : ∀ X, P X ≤ Q X)
  (hP : ∀ {X Y : C} (f : X ⟶ Y), P X ≤ (P Y).comap (A.map f).hom)
  (hQ : ∀ {X Y : C} (f : X ⟶ Y), Q X ≤ (Q Y).comap (A.map f).hom)
  (P' Q' : ∀ X : C, Submodule R (B.obj X)) (h' : ∀ X, P' X ≤ Q' X)
  (hP' : ∀ {X Y : C} (f : X ⟶ Y), P' X ≤ (P' Y).comap (B.map f).hom)
  (hQ' : ∀ {X Y : C} (f : X ⟶ Y), Q' X ≤ (Q' Y).comap (B.map f).hom)

/-- **The actual factor rows give a native positive connecting natural transformation.**
Its component at `X` is exactly native `singleδ` of the earned row at `X`.
Its source naturality is the native triangle square of the actual row map.

Source: derived here.
-/
def submoduleFactorDeltaNatTrans :
    submoduleFactorRowFunctor A P Q h hP hQ ⋙
        (ShortComplex.π₃ : ShortComplex (ModuleCat.{v} R) ⥤ ModuleCat.{v} R) ⋙
        singleFunctor (ModuleCat.{v} R) 0 ⟶
      submoduleFactorRowFunctor A P Q h hP hQ ⋙
        (ShortComplex.π₁ : ShortComplex (ModuleCat.{v} R) ⥤ ModuleCat.{v} R) ⋙
        singleFunctor (ModuleCat.{v} R) 0 ⋙
        shiftFunctor (DerivedCategory (ModuleCat.{v} R)) (1 : ℤ) where
  app X := (submoduleFactorRow_shortExact (h X)).singleδ
  naturality {X Y} f :=
    ((submoduleFactorRow_shortExact (h X)).singleTriangle.map
      (submoduleFactorRow_shortExact (h Y))
      ((submoduleFactorRowFunctor A P Q h hP hQ).map f)).comm₃

/-- **The connecting transformation retains the original native component.**
No coefficient or model normalization changes the boundary morphism.

Source: derived here.
-/
theorem submoduleFactorDeltaNatTrans_app (X : C) :
    (submoduleFactorDeltaNatTrans A P Q h hP hQ).app X =
      (submoduleFactorRow_shortExact (h X)).singleδ :=
  rfl

/-- **An actual coefficient transformation commutes with the native connecting transformation.**
The first and final coefficient maps are the native kernel restrictions and
quotient maps from the original module transformation. All source categories
and module worlds remain unchanged.

Source: derived here.
-/
theorem submoduleFactorDeltaNatTrans_coefficient (α : A ⟶ B)
    (αP : ∀ X, P X ≤ (P' X).comap (α.app X).hom)
    (αQ : ∀ X, Q X ≤ (Q' X).comap (α.app X).hom) :
    Functor.whiskerRight (Functor.whiskerRight
        (submoduleFactorCoefficientNatTrans A B P Q h hP hQ P' Q' h' hP' hQ'
          α αP αQ) (ShortComplex.π₃ : _ ⥤ ModuleCat.{v} R))
        (singleFunctor (ModuleCat.{v} R) 0) ≫
        submoduleFactorDeltaNatTrans B P' Q' h' hP' hQ' =
      submoduleFactorDeltaNatTrans A P Q h hP hQ ≫
        Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight
          (submoduleFactorCoefficientNatTrans A B P Q h hP hQ P' Q' h' hP' hQ'
            α αP αQ) (ShortComplex.π₁ : _ ⥤ ModuleCat.{v} R))
          (singleFunctor (ModuleCat.{v} R) 0))
          (shiftFunctor (DerivedCategory (ModuleCat.{v} R)) (1 : ℤ)) := by
  apply NatTrans.ext
  funext X
  exact ((submoduleFactorRow_shortExact (h X)).singleTriangle.map
    (submoduleFactorRow_shortExact (h' X))
    ((submoduleFactorCoefficientNatTrans A B P Q h hP hQ P' Q' h' hP' hQ'
      α αP αQ).app X)).comm₃

/-- **Original coefficient maps retain their concrete kernel boundary square at each object.**
This is the component law on the actual native restrictions and quotient
maps, independently of any invertibility of the coefficient transformation.

Source: derived here.
-/
theorem submoduleFactorDeltaNatTrans_coefficient_component (α : A ⟶ B)
    (αP : ∀ X, P X ≤ (P' X).comap (α.app X).hom)
    (αQ : ∀ X, Q X ≤ (Q' X).comap (α.app X).hom) (X : C) :
    (submoduleFactorDeltaNatTrans A P Q h hP hQ).app X ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.factorKernelMap (h X) (h' X)
            (α.app X).hom (αP X) (αQ X))))⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom ((Q X).mapQ (Q' X) (α.app X).hom (αQ X))) ≫
        (submoduleFactorDeltaNatTrans B P' Q' h' hP' hQ').app X :=
  submoduleFactorRow_singleDelta_naturality (h X) (h' X) (α.app X).hom (αP X) (αQ X)

/-- **The concrete relative quotient reads the same pointwise diagram boundary.**
The map uses the earned first isomorphism theorem at `X`, with identity on
the final quotient. It claims no natural choice of section of an extension.

Source: derived here.
-/
theorem relativeSubmoduleDelta_reader (X : C) :
    (relativeSubmoduleRow_shortExact (h X)).singleδ =
      (submoduleFactorDeltaNatTrans A P Q h hP hQ).app X ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom
            (Submodule.relativeQuotientKernelEquiv (h X)).symm.toLinearMap))⟦(1 : ℤ)⟧' :=
  relativeSubmoduleRow_singleDelta_reader (h X)

end CategoryTheory.ShortComplex
