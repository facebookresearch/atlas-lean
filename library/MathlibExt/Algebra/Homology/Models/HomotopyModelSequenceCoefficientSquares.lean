/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyModelHomologySequences
public import MathlibExt.Algebra.Homology.Models.HomotopyEquivChoiceCoherence

/-!
# Coefficient rectangles of actual homotopy-model homology sequences

The three original model equivalences and their weak source-map squares give
native component Isos of image-homology sequences. Arbitrary coefficient
transformations act by native ShortComplex.mapNatTrans. Original model-map
naturality earns forward/inverse rectangles and successive-coefficient order.

Pointwise homotopies of alternative original model maps identify the sequence
Isos. This is independence of supplied model choices, not a preferred-model,
comparison-Iso or coefficient-exactness premise.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S M : ShortComplex (HomologicalComplex C c))
  (e₁ : HomotopyEquiv S.X₁ M.X₁) (e₂ : HomotopyEquiv S.X₂ M.X₂)
  (e₃ : HomotopyEquiv S.X₃ M.X₃)
  (h₁₂ : Homotopy (e₁.hom ≫ M.f) (S.f ≫ e₂.hom))
  (h₂₃ : Homotopy (e₂.hom ≫ M.g) (S.g ≫ e₃.hom))
  (F G : C ⥤ D) [F.Additive] [G.Additive] (i : ι)

/-- An arbitrary coefficient transformation gives the forward rectangle of
actual model image-homology sequences. Native short-complex transformations
act on the original vertex complexes, while native model homology Isos commute
with them without assuming coefficient exactness or transformation invertibility. -/
theorem imageHomologySequence_coefficient_hom (τ : F ⟶ G) :
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).hom ≫
      M.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) =
    S.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
      (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ G i).hom := by
  apply ShortComplex.Hom.ext
  · exact coefficient_hom F G e₁ i τ
  · exact coefficient_hom F G e₂ i τ
  · exact coefficient_hom F G e₃ i τ

/-- The inverse sequence rectangle uses the original inverse model chain
maps in the same coefficient order. The inverse components are native mapped
HomotopyEquiv homology inverses, with no compatible inverse source-square or
expected homology-comparison premise supplied separately. -/
theorem imageHomologySequence_coefficient_inv (τ : F ⟶ G) :
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).inv ≫
      S.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) =
    M.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
      (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ G i).inv := by
  apply ShortComplex.Hom.ext
  · exact coefficient_inv F G e₁ i τ
  · exact coefficient_inv F G e₂ i τ
  · exact coefficient_inv F G e₃ i τ

section SuccessiveCoefficients

variable (H : C ⥤ D) [H.Additive]

/-- Two successive arbitrary coefficient transformations preserve their
stated order in the forward model-sequence rectangle. Each component is the
native original-map coefficient law, so no composite homology square or
preservation of exactness is an additional input. -/
theorem imageHomologySequence_coefficient_comp_hom (τ : F ⟶ G) (υ : G ⟶ H) :
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).hom ≫
      M.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
        M.mapNatTrans (whiskerRight (υ.mapHomologicalComplex c) (homologyFunctor D c i)) =
    S.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
      S.mapNatTrans (whiskerRight (υ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
        (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ H i).hom := by
  apply ShortComplex.Hom.ext
  · exact coefficient_comp_hom F G e₁ i H τ υ
  · exact coefficient_comp_hom F G e₂ i H τ υ
  · exact coefficient_comp_hom F G e₃ i H τ υ

/-- The inverse rectangle of two successive coefficient transformations
uses the same original coefficient order on all three vertices. Native model
inverses and their original inverse-chain-map naturality provide the law,
without an invertible or exact coefficient comparison. -/
theorem imageHomologySequence_coefficient_comp_inv (τ : F ⟶ G) (υ : G ⟶ H) :
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).inv ≫
      S.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
        S.mapNatTrans (whiskerRight (υ.mapHomologicalComplex c) (homologyFunctor D c i)) =
    M.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
      M.mapNatTrans (whiskerRight (υ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
        (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ H i).inv := by
  apply ShortComplex.Hom.ext
  · exact coefficient_comp_inv F G e₁ i H τ υ
  · exact coefficient_comp_inv F G e₂ i H τ υ
  · exact coefficient_comp_inv F G e₃ i H τ υ

end SuccessiveCoefficients

section ModelChoice

variable (e₁' : HomotopyEquiv S.X₁ M.X₁) (e₂' : HomotopyEquiv S.X₂ M.X₂)
  (e₃' : HomotopyEquiv S.X₃ M.X₃)
  (h₁₂' : Homotopy (e₁'.hom ≫ M.f) (S.f ≫ e₂'.hom))
  (h₂₃' : Homotopy (e₂'.hom ≫ M.g) (S.g ≫ e₃'.hom))

/-- Original forward homotopies of all three supplied model choices identify
their actual image-homology sequence Isos. Each native component is determined
by its forward map, so inverse homotopies or a global preferred-model choice
are not supplied as outcome assumptions. -/
theorem imageHomologySequence_model_choice
    (choice₁ : Homotopy e₁.hom e₁'.hom) (choice₂ : Homotopy e₂.hom e₂'.hom)
    (choice₃ : Homotopy e₃.hom e₃'.hom) :
    imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i =
      imageHomologySequenceModelIso S M e₁' e₂' e₃' h₁₂' h₂₃' F i := by
  apply Iso.ext
  apply ShortComplex.Hom.ext
  · exact congrArg Iso.hom (modelIso_eq_of_forward_homotopy F e₁ e₁' i choice₁)
  · exact congrArg Iso.hom (modelIso_eq_of_forward_homotopy F e₂ e₂' i choice₂)
  · exact congrArg Iso.hom (modelIso_eq_of_forward_homotopy F e₃ e₃' i choice₃)

end ModelChoice

end HomologicalComplex.NativeHomotopyModels
