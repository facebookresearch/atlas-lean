/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ConnesSBI
public import MathlibExt.Algebra.Homology.SBISequence.CoefficientExactness

/-!
# Coefficients of the SBI diagram of a chain presentation

The short exact sequence of a presentation supplies its exact SBI diagram. Applying
coefficients retains the original three homology arrows. Presentation maps and
coefficient transformations give natural squares in every degree and along every
finite periodicity interval.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD

namespace CategoryTheory.ConnesSBIPresentation

open CategoryTheory.Limits CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Apply coefficients to the SBI diagram earned from the original short exact sequence. -/
abbrev coefficientDiagram (P : ConnesSBIPresentation (A := C)) :
    NatSBIDiagram (A := D) := mapCoefficientObj F P.sbiDiagram

/-- Original presentation maps and their coefficient images form the SBI coefficient functor. -/
def coefficientDiagramFunctor : ConnesSBIPresentation (A := C) ⥤ NatSBIDiagram (A := D) :=
  sbiDiagramFunctor (A := C) ⋙ mapCoefficients F

/-- The ordinary coefficient object is the image of the original ordinary homology. -/
@[simp]
lemma coefficientDiagram_H (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (coefficientDiagram F P).H n = F.obj (P.ordinary.homology n) := rfl

/-- The cyclic coefficient object is the image of the original cyclic homology. -/
@[simp]
lemma coefficientDiagram_HC (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (coefficientDiagram F P).HC n = F.obj (P.HC n) := rfl

/-- Coefficients retain the original inclusion map in every degree. -/
@[simp]
lemma coefficientDiagram_I (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (coefficientDiagram F P).I n = F.map (P.I n) := rfl

/-- Coefficients retain the original periodicity map in every degree. -/
@[simp]
lemma coefficientDiagram_S (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (coefficientDiagram F P).S n = F.map (P.S n) := rfl

/-- Coefficients retain the original connecting map in every degree. -/
@[simp]
lemma coefficientDiagram_B (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (coefficientDiagram F P).B n = F.map (P.B n) := rfl

/-- The coefficient functor retains the original ordinary homology component of a map. -/
@[simp]
lemma coefficientDiagramFunctor_map_hMap {P Q : ConnesSBIPresentation (A := C)}
    (f : P ⟶ Q) (n : ℕ) :
    ((coefficientDiagramFunctor F).map f).hMap n = F.map (f.hMap n) := rfl

/-- The coefficient functor retains the original cyclic homology component of a map. -/
@[simp]
lemma coefficientDiagramFunctor_map_hcMap {P Q : ConnesSBIPresentation (A := C)}
    (f : P ⟶ Q) (n : ℕ) :
    ((coefficientDiagramFunctor F).map f).hcMap n = F.map (f.hcMap n) := rfl

/-- Coefficient transformations act by their original components on the earned SBI diagram. -/
def coefficientDiagramNatTrans (G : C ⥤ D) [G.PreservesZeroMorphisms] (α : F ⟶ G) :
    coefficientDiagramFunctor F ⟶ coefficientDiagramFunctor G :=
  Functor.whiskerLeft (sbiDiagramFunctor (A := C)) (mapCoefficientNatTrans F G α)

/-- The ordinary component is the original transformation at the original ordinary homology. -/
@[simp]
lemma coefficientDiagramNatTrans_hMap (G : C ⥤ D) [G.PreservesZeroMorphisms]
    (α : F ⟶ G) (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    ((coefficientDiagramNatTrans F G α).app P).hMap n = α.app (P.ordinary.homology n) := rfl

/-- The cyclic component is the original transformation at the original cyclic homology. -/
@[simp]
lemma coefficientDiagramNatTrans_hcMap (G : C ⥤ D) [G.PreservesZeroMorphisms]
    (α : F ⟶ G) (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    ((coefficientDiagramNatTrans F G α).app P).hcMap n = α.app (P.HC n) := rfl

/-- Coefficients retain every original iterated periodicity map of the presentation. -/
lemma coefficientDiagram_iteratedS (P : ConnesSBIPresentation (A := C)) (n k : ℕ) :
    (coefficientDiagram F P).iteratedS n k = F.map (P.sbiDiagram.iteratedS n k) :=
  P.sbiDiagram.mapCoefficientObj_iteratedS F n k

/-- Original presentation maps commute with the complete coefficient periodicity interval. -/
@[reassoc]
lemma coefficientDiagram_iteratedS_naturality {P Q : ConnesSBIPresentation (A := C)}
    (f : P ⟶ Q) (n k : ℕ) :
    (coefficientDiagram F P).iteratedS n k ≫ F.map (f.hcMap n) =
      F.map (f.hcMap (evenDegree n k)) ≫ (coefficientDiagram F Q).iteratedS n k :=
  (coefficientDiagram F P).iteratedS_naturality ((coefficientDiagramFunctor F).map f) n k

/-- Coefficient transformations retain the complete original periodicity interval square. -/
@[reassoc]
lemma coefficientDiagramNatTrans_iteratedS (G : C ⥤ D) [G.PreservesZeroMorphisms]
    (α : F ⟶ G) (P : ConnesSBIPresentation (A := C)) (n k : ℕ) :
    (coefficientDiagram F P).iteratedS n k ≫ α.app (P.HC n) =
      α.app (P.HC (evenDegree n k)) ≫ (coefficientDiagram G P).iteratedS n k :=
  (coefficientDiagram F P).iteratedS_naturality ((coefficientDiagramNatTrans F G α).app P) n k

/-- Vanishing ordinary homology gives a coefficient periodicity isomorphism without exact F. -/
def coefficientPeriodicityIso (P : ConnesSBIPresentation (A := C)) (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (P.ordinary.homology (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (P.ordinary.homology (evenDegree n r + 2))) :
    F.obj (P.HC (evenDegree n k)) ≅ F.obj (P.HC n) :=
  P.sbiDiagram.coefficientPeriodicityIso P.sbiDiagram_exact F n k h₁ h₂

/-- The coefficient isomorphism has the original coefficient periodicity composite as hom. -/
@[simp]
lemma coefficientPeriodicityIso_hom (P : ConnesSBIPresentation (A := C)) (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (P.ordinary.homology (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (P.ordinary.homology (evenDegree n r + 2))) :
    (coefficientPeriodicityIso F P n k h₁ h₂).hom =
      (coefficientDiagram F P).iteratedS n k :=
  P.sbiDiagram.coefficientPeriodicityIso_hom P.sbiDiagram_exact F n k h₁ h₂

end CategoryTheory.ConnesSBIPresentation

namespace CategoryTheory.ConnesSBIPresentation

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]

/-- Homology-preserving coefficients carry the exactness earned from the original short complex. -/
lemma coefficientDiagram_exact (P : ConnesSBIPresentation (A := C)) :
    (coefficientDiagram F P).Exact :=
  NatSBIDiagram.mapCoefficientObj_exact F P.sbiDiagram P.sbiDiagram_exact

end CategoryTheory.ConnesSBIPresentation
