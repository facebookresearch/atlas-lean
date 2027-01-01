/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SBISequence.ExactPeriodicity

/-!
# Natural periodicity isomorphisms of SBI diagrams

An original diagram of exact SBI sequences gives a natural periodicity isomorphism
when the two adjacent ordinary groups vanish at every step. Any coefficient functor
carries this earned isomorphism to a natural isomorphism. Coefficient transformations
retain the square on the original cyclic objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uA vA uD vD

namespace CategoryTheory.NatSBIDiagram

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : Type uA} [Category.{vA} A]
  (J : A ⥤ NatSBIDiagram (A := C)) (hJ : ∀ X, (J.obj X).Exact)
  (n k : ℕ)
  (h₁ : ∀ X r, r < k → IsZero ((J.obj X).H (evenDegree n r + 1)))
  (h₂ : ∀ X r, r < k → IsZero ((J.obj X).H (evenDegree n r + 2)))

/-- The original iterated periodicity maps give a natural isomorphism of cyclic evaluations. -/
def periodicFunctorNatIso : J ⋙ evalHC (evenDegree n k) ≅ J ⋙ evalHC n :=
  NatIso.ofComponents
    (fun X => (J.obj X).periodicityIso (hJ X) n k (h₁ X) (h₂ X)) (by
      intro X Y f
      exact ((J.obj X).iteratedS_naturality (J.map f) n k).symm)

/-- Every original component of the natural isomorphism is the original iterated S map. -/
@[simp]
lemma periodicFunctorNatIso_hom_app (X : A) :
    (periodicFunctorNatIso J hJ n k h₁ h₂).hom.app X = (J.obj X).iteratedS n k := rfl

/-- Every inverse component is the earned inverse periodicity map of the original SBI object. -/
@[simp]
lemma periodicFunctorNatIso_inv_app (X : A) :
    (periodicFunctorNatIso J hJ n k h₁ h₂).inv.app X =
      ((J.obj X).periodicityIso (hJ X) n k (h₁ X) (h₂ X)).inv := rfl

/-- The inverse natural isomorphism retains the two original cyclic components of every map. -/
@[reassoc]
lemma periodicFunctorNatIso_inv_naturality {X Y : A} (f : X ⟶ Y) :
    (J.map f).hcMap n ≫ (periodicFunctorNatIso J hJ n k h₁ h₂).inv.app Y =
      (periodicFunctorNatIso J hJ n k h₁ h₂).inv.app X ≫
        (J.map f).hcMap (evenDegree n k) :=
  (periodicFunctorNatIso J hJ n k h₁ h₂).inv.naturality f

variable {D : Type uD} [Category.{vD} D] (F : C ⥤ D)

/-- Any coefficient functor carries the earned periodicity isomorphism of cyclic evaluations. -/
def periodicFunctorCoefficientNatIso :
    (J ⋙ evalHC (evenDegree n k)) ⋙ F ≅ (J ⋙ evalHC n) ⋙ F :=
  NatIso.ofComponents
    (fun X => F.mapIso ((J.obj X).periodicityIso (hJ X) n k (h₁ X) (h₂ X))) (by
      intro X Y f
      change F.map ((J.map f).hcMap (evenDegree n k)) ≫
          F.map ((J.obj Y).iteratedS n k) =
        F.map ((J.obj X).iteratedS n k) ≫ F.map ((J.map f).hcMap n)
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map ((J.obj X).iteratedS_naturality (J.map f) n k).symm)

/-- The coefficient natural isomorphism retains the image of the original iterated S component. -/
@[simp]
lemma periodicFunctorCoefficientNatIso_hom_app (X : A) :
    (periodicFunctorCoefficientNatIso J hJ n k h₁ h₂ F).hom.app X =
      F.map ((J.obj X).iteratedS n k) := rfl

/-- The inverse coefficient component retains the image of the original earned inverse. -/
@[simp]
lemma periodicFunctorCoefficientNatIso_inv_app (X : A) :
    (periodicFunctorCoefficientNatIso J hJ n k h₁ h₂ F).inv.app X =
      F.map (((J.obj X).periodicityIso (hJ X) n k (h₁ X) (h₂ X)).inv) := rfl

/-- Original coefficient transformations commute with the periodicity natural isomorphisms. -/
lemma periodicFunctorCoefficientNatIso_naturality (G : C ⥤ D) (α : F ⟶ G) :
    Functor.whiskerLeft (J ⋙ evalHC (evenDegree n k)) α ≫
        (periodicFunctorCoefficientNatIso J hJ n k h₁ h₂ G).hom =
      (periodicFunctorCoefficientNatIso J hJ n k h₁ h₂ F).hom ≫
        Functor.whiskerLeft (J ⋙ evalHC n) α := by
  apply NatTrans.ext
  funext X
  change α.app ((J.obj X).HC (evenDegree n k)) ≫ G.map ((J.obj X).iteratedS n k) =
    F.map ((J.obj X).iteratedS n k) ≫ α.app ((J.obj X).HC n)
  exact (α.naturality ((J.obj X).iteratedS n k)).symm

/-- The original coefficient inverse components retain the opposite naturality square. -/
lemma periodicFunctorCoefficientNatIso_inv_naturality (G : C ⥤ D) (α : F ⟶ G) :
    Functor.whiskerLeft (J ⋙ evalHC n) α ≫
        (periodicFunctorCoefficientNatIso J hJ n k h₁ h₂ G).inv =
      (periodicFunctorCoefficientNatIso J hJ n k h₁ h₂ F).inv ≫
        Functor.whiskerLeft (J ⋙ evalHC (evenDegree n k)) α := by
  apply NatTrans.ext
  funext X
  change α.app ((J.obj X).HC n) ≫
      G.map (((J.obj X).periodicityIso (hJ X) n k (h₁ X) (h₂ X)).inv) =
    F.map (((J.obj X).periodicityIso (hJ X) n k (h₁ X) (h₂ X)).inv) ≫
      α.app ((J.obj X).HC (evenDegree n k))
  exact (α.naturality (((J.obj X).periodicityIso (hJ X) n k (h₁ X) (h₂ X)).inv)).symm

end CategoryTheory.NatSBIDiagram
