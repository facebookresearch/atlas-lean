/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ConnesSBI.Coefficients
public import MathlibExt.Algebra.Homology.SBISequence.PeriodicFunctor

/-!
# Natural periodicity for diagrams of chain-level SBI presentations

The original short exact sequences earn the exactness hypotheses for the SBI
periodicity theorem. Only objectwise vanishing of the original ordinary homology is
supplied. The resulting cyclic natural isomorphisms retain every original diagram
map and remain natural under arbitrary coefficient transformations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uA vA uD vD

namespace CategoryTheory.ConnesSBIPresentation

open CategoryTheory.Limits CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : Type uA} [Category.{vA} A]
  (J : A ⥤ ConnesSBIPresentation (A := C)) (n k : ℕ)
  (h₁ : ∀ X r, r < k → IsZero ((J.obj X).ordinary.homology (evenDegree n r + 1)))
  (h₂ : ∀ X r, r < k → IsZero ((J.obj X).ordinary.homology (evenDegree n r + 2)))

/-- Original short exact presentations give a natural cyclic periodicity isomorphism. -/
def periodicityNatIso :
    (J ⋙ sbiDiagramFunctor) ⋙ evalHC (evenDegree n k) ≅
      (J ⋙ sbiDiagramFunctor) ⋙ evalHC n :=
  periodicFunctorNatIso (J ⋙ sbiDiagramFunctor) (fun X => (J.obj X).sbiDiagram_exact)
    n k h₁ h₂

/-- The natural isomorphism component is the original presentation's iterated periodicity map. -/
@[simp]
lemma periodicityNatIso_hom_app (X : A) :
    (periodicityNatIso J n k h₁ h₂).hom.app X = (J.obj X).sbiDiagram.iteratedS n k := rfl

/-- The naturality square retains the original cyclic homology maps of the presentation diagram. -/
@[reassoc]
lemma periodicityNatIso_naturality {X Y : A} (f : X ⟶ Y) :
    (J.map f).hcMap (evenDegree n k) ≫ (periodicityNatIso J n k h₁ h₂).hom.app Y =
      (periodicityNatIso J n k h₁ h₂).hom.app X ≫ (J.map f).hcMap n :=
  (periodicityNatIso J n k h₁ h₂).hom.naturality f

/-- Vanishing above one bound gives natural periodicity in every later cyclic degree. -/
def eventualPeriodicityNatIso (N : ℕ)
    (hH : ∀ X m, N < m → IsZero ((J.obj X).ordinary.homology m)) (hn : N ≤ n) :
    (J ⋙ sbiDiagramFunctor) ⋙ evalHC (evenDegree n k) ≅
      (J ⋙ sbiDiagramFunctor) ⋙ evalHC n :=
  periodicityNatIso J n k
    (fun X r _ => hH X _ (by rw [evenDegree_eq]; omega))
    (fun X r _ => hH X _ (by rw [evenDegree_eq]; omega))

/-- Eventual periodicity retains the original iterated component in every object of the diagram. -/
@[simp]
lemma eventualPeriodicityNatIso_hom_app (N : ℕ)
    (hH : ∀ X m, N < m → IsZero ((J.obj X).ordinary.homology m)) (hn : N ≤ n) (X : A) :
    (eventualPeriodicityNatIso J n k N hH hn).hom.app X =
      (J.obj X).sbiDiagram.iteratedS n k := rfl

variable {D : Type uD} [Category.{vD} D] (F : C ⥤ D)

/-- Every coefficient functor carries the periodicity isomorphism earned by the original diagram. -/
def periodicityCoefficientNatIso :
    ((J ⋙ sbiDiagramFunctor) ⋙ evalHC (evenDegree n k)) ⋙ F ≅
      ((J ⋙ sbiDiagramFunctor) ⋙ evalHC n) ⋙ F :=
  periodicFunctorCoefficientNatIso (J ⋙ sbiDiagramFunctor)
    (fun X => (J.obj X).sbiDiagram_exact) n k h₁ h₂ F

/-- The coefficient natural isomorphism has the image of the original iterated S component. -/
@[simp]
lemma periodicityCoefficientNatIso_hom_app (X : A) :
    (periodicityCoefficientNatIso J n k h₁ h₂ F).hom.app X =
      F.map ((J.obj X).sbiDiagram.iteratedS n k) := rfl

/-- Coefficient transformations retain their original square on all cyclic homology components. -/
lemma periodicityCoefficientNatIso_naturality (G : C ⥤ D) (α : F ⟶ G) :
    Functor.whiskerLeft ((J ⋙ sbiDiagramFunctor) ⋙ evalHC (evenDegree n k)) α ≫
        (periodicityCoefficientNatIso J n k h₁ h₂ G).hom =
      (periodicityCoefficientNatIso J n k h₁ h₂ F).hom ≫
        Functor.whiskerLeft ((J ⋙ sbiDiagramFunctor) ⋙ evalHC n) α :=
  periodicFunctorCoefficientNatIso_naturality (J ⋙ sbiDiagramFunctor)
    (fun X => (J.obj X).sbiDiagram_exact) n k h₁ h₂ F G α

end CategoryTheory.ConnesSBIPresentation
