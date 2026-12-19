/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyModelHomologySequences
public import MathlibExt.Algebra.Homology.Models.HomotopyEquivFunctorComposition

/-!
# Native coefficient-functor composition on actual model homology sequences

The original short complex and its three supplied weak homotopy models may be
mapped by two successive additive coefficients. The native complex-composition
Iso identifies this image with the composite coefficient image. Its original
model-map naturality gives forward and inverse sequence rectangles.

All sequence components are native mapped homotopy-equivalence homology Isos.
The complex comparison is the existing native Iso for Iso.refl of the composite
coefficient; no new comparison factory or preservation of original homology is used.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD uE vE

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (S M : ShortComplex (HomologicalComplex C c))
  (e₁ : HomotopyEquiv S.X₁ M.X₁) (e₂ : HomotopyEquiv S.X₂ M.X₂)
  (e₃ : HomotopyEquiv S.X₃ M.X₃)
  (h₁₂ : Homotopy (e₁.hom ≫ M.f) (S.f ≫ e₂.hom))
  (h₂₃ : Homotopy (e₂.hom ≫ M.g) (S.g ≫ e₃.hom))
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] (i : ι)

/-- The native complex-composition comparison commutes with the forward
actual model homology sequence Iso. The intermediate source homotopies are
the native images of the original chain homotopies, so neither coefficient
needs to preserve original homology, exactness or projectivity. -/
theorem imageHomologySequence_functor_comp_hom :
    let hF₁₂ : Homotopy
        ((F.mapHomotopyEquiv e₁).hom ≫ (F.mapHomologicalComplex c).map M.f)
        ((F.mapHomologicalComplex c).map S.f ≫ (F.mapHomotopyEquiv e₂).hom) :=
      by simpa only [Functor.map_comp] using F.mapHomotopy h₁₂
    let hF₂₃ : Homotopy
        ((F.mapHomotopyEquiv e₂).hom ≫ (F.mapHomologicalComplex c).map M.g)
        ((F.mapHomologicalComplex c).map S.g ≫ (F.mapHomotopyEquiv e₃).hom) :=
      by simpa only [Functor.map_comp] using F.mapHomotopy h₂₃
    (imageHomologySequenceModelIso (S.map (F.mapHomologicalComplex c))
      (M.map (F.mapHomologicalComplex c)) (F.mapHomotopyEquiv e₁)
      (F.mapHomotopyEquiv e₂) (F.mapHomotopyEquiv e₃) hF₁₂ hF₂₃ G i).hom ≫
        (M.mapNatIso (isoWhiskerRight
          (Functor.mapHomologicalComplexCompIso (F := F) (G := G)
            (Iso.refl (F ⋙ G)) c) (homologyFunctor E c i))).hom =
    (S.mapNatIso (isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (F := F) (G := G)
        (Iso.refl (F ⋙ G)) c) (homologyFunctor E c i))).hom ≫
      (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ (F ⋙ G) i).hom := by
  dsimp only
  apply ShortComplex.Hom.ext
  · exact functor_composition_hom F G e₁ i
  · exact functor_composition_hom F G e₂ i
  · exact functor_composition_hom F G e₃ i

/-- The same existing complex-composition Iso gives the inverse original
model-sequence rectangle. Its three inverse components are the actual native
model inclusions after coefficients, with no compatible inverse homotopies
or expected final homology comparison supplied as an assumption. -/
theorem imageHomologySequence_functor_comp_inv :
    let hF₁₂ : Homotopy
        ((F.mapHomotopyEquiv e₁).hom ≫ (F.mapHomologicalComplex c).map M.f)
        ((F.mapHomologicalComplex c).map S.f ≫ (F.mapHomotopyEquiv e₂).hom) :=
      by simpa only [Functor.map_comp] using F.mapHomotopy h₁₂
    let hF₂₃ : Homotopy
        ((F.mapHomotopyEquiv e₂).hom ≫ (F.mapHomologicalComplex c).map M.g)
        ((F.mapHomologicalComplex c).map S.g ≫ (F.mapHomotopyEquiv e₃).hom) :=
      by simpa only [Functor.map_comp] using F.mapHomotopy h₂₃
    (imageHomologySequenceModelIso (S.map (F.mapHomologicalComplex c))
      (M.map (F.mapHomologicalComplex c)) (F.mapHomotopyEquiv e₁)
      (F.mapHomotopyEquiv e₂) (F.mapHomotopyEquiv e₃) hF₁₂ hF₂₃ G i).inv ≫
        (S.mapNatIso (isoWhiskerRight
          (Functor.mapHomologicalComplexCompIso (F := F) (G := G)
            (Iso.refl (F ⋙ G)) c) (homologyFunctor E c i))).hom =
    (M.mapNatIso (isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (F := F) (G := G)
        (Iso.refl (F ⋙ G)) c) (homologyFunctor E c i))).hom ≫
      (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ (F ⋙ G) i).inv := by
  dsimp only
  apply ShortComplex.Hom.ext
  · exact functor_composition_inv F G e₁ i
  · exact functor_composition_inv F G e₂ i
  · exact functor_composition_inv F G e₃ i

end HomologicalComplex.NativeHomotopyModels
