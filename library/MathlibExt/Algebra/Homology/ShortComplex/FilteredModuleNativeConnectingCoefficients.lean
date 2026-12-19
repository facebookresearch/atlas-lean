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
# connecting transformations for filtered module diagrams

The factor rows of an arbitrary module-valued diagram give a degree-one connecting natural
transformation. Filtration-preserving coefficient
transformations commute with it. These are pointwise connecting maps
and coefficient squares, not an unbounded derived-functor construction
or a claim about limits of extensions.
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

/-- **The factor rows define a connecting natural transformation.**
At X its component is `singleδ` of the factor row. Maps of these rows give
the connecting-morphism naturality square.
-/
def submoduleFactorDeltaNatTrans :
    submoduleFactorRowFunctor A P Q h hP hQ ⋙
        (ShortComplex.π₃ : ShortComplex (ModuleCat.{v} R) ⥤ ModuleCat.{v} R) ⋙
        DerivedCategory.singleFunctor (ModuleCat.{v} R) 0 ⟶
      submoduleFactorRowFunctor A P Q h hP hQ ⋙
        (ShortComplex.π₁ : ShortComplex (ModuleCat.{v} R) ⥤ ModuleCat.{v} R) ⋙
        DerivedCategory.singleFunctor (ModuleCat.{v} R) 0 ⋙
        shiftFunctor (DerivedCategory (ModuleCat.{v} R)) (1 : ℤ) where
  app X := (submoduleFactorRow_shortExact (h X)).singleδ
  naturality {X Y} f :=
    (ShortComplex.ShortExact.singleTriangle.map (submoduleFactorRow_shortExact (h X))
      (submoduleFactorRow_shortExact (h Y))
      ((submoduleFactorRowFunctor A P Q h hP hQ).map f)).comm₃.symm

/-- **The connecting transformation retains the component.**
No coefficient or model normalization changes the boundary morphism.
-/
theorem submoduleFactorDeltaNatTrans_app (X : C) :
    (submoduleFactorDeltaNatTrans A P Q h hP hQ).app X =
      (submoduleFactorRow_shortExact (h X)).singleδ :=
  rfl

/-- **A coefficient transformation commutes with the connecting transformation.**
The first and final coefficient maps are the kernel restrictions and
Quotient maps from the module transformation. All source categories
and module worlds remain unchanged.
-/
theorem submoduleFactorDeltaNatTrans_coefficient (α : A ⟶ B)
    (αP : ∀ X, P X ≤ (P' X).comap (α.app X).hom)
    (αQ : ∀ X, Q X ≤ (Q' X).comap (α.app X).hom) :
    Functor.whiskerRight (Functor.whiskerRight
        (submoduleFactorCoefficientNatTrans A B P Q h hP hQ P' Q' h' hP' hQ'
          α αP αQ) (ShortComplex.π₃ : _ ⥤ ModuleCat.{v} R))
        (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0) ≫
        submoduleFactorDeltaNatTrans B P' Q' h' hP' hQ' =
      submoduleFactorDeltaNatTrans A P Q h hP hQ ≫
        Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight
          (submoduleFactorCoefficientNatTrans A B P Q h hP hQ P' Q' h' hP' hQ'
            α αP αQ) (ShortComplex.π₁ : _ ⥤ ModuleCat.{v} R))
          (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0))
          (shiftFunctor (DerivedCategory (ModuleCat.{v} R)) (1 : ℤ)) := by
  apply NatTrans.ext
  funext X
  exact (ShortComplex.ShortExact.singleTriangle.map (submoduleFactorRow_shortExact (h X))
    (submoduleFactorRow_shortExact (h' X))
    ((submoduleFactorCoefficientNatTrans A B P Q h hP hQ P' Q' h' hP' hQ'
      α αP αQ).app X)).comm₃.symm

/-- **coefficient maps retain their concrete kernel boundary square at each object.**
This is the component law on the restrictions and quotient
maps, independently of any invertibility of the coefficient transformation.
-/
theorem submoduleFactorDeltaNatTrans_coefficient_component (α : A ⟶ B)
    (αP : ∀ X, P X ≤ (P' X).comap (α.app X).hom)
    (αQ : ∀ X, Q X ≤ (Q' X).comap (α.app X).hom) (X : C) :
    (submoduleFactorDeltaNatTrans A P Q h hP hQ).app X ≫
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.factorKernelMap (h X) (h' X)
            (α.app X).hom (αP X) (αQ X))))⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom ((Q X).mapQ (Q' X) (α.app X).hom (αQ X))) ≫
        (submoduleFactorDeltaNatTrans B P' Q' h' hP' hQ').app X :=
  submoduleFactorRow_singleDelta_naturality (h X) (h' X) (α.app X).hom (αP X) (αQ X)

/-- **The relative quotient identifies the pointwise connecting map.**
The relative-quotient/kernel isomorphism at X and the identity on the final
Quotient give this comparison.
-/
theorem relativeSubmoduleDelta_reader (X : C) :
    (relativeSubmoduleRow_shortExact (h X)).singleδ =
      (submoduleFactorDeltaNatTrans A P Q h hP hQ).app X ≫
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom
            (Submodule.relativeQuotientKernelEquiv (h X)).symm.toLinearMap))⟦(1 : ℤ)⟧' :=
  relativeSubmoduleRow_singleDelta_reader (h X)

end CategoryTheory.ShortComplex
