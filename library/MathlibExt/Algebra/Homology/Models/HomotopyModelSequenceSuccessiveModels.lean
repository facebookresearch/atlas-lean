/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyModelHomologySequences
public import MathlibExt.Algebra.Homology.Models.HomotopyEquivSuccessiveModels

/-!
# Successive actual weak model sequences and their native homology maps

Two stages of original weak model source squares compose using native chain
homotopy composition. The resulting homotopy belongs to the actual native
transitive HomotopyEquiv, not to an assumed final homology comparison.

Native model sequence homology Isos compose in the original forward order and
reverse inverse order. All complex shapes and additive coefficients are allowed;
there is no coefficient-exactness or desired sequence-Iso premise.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]

/-- Two original weak model squares compose to an actual chain homotopy for
the native transitive model maps. Native left/right composition and equality
homotopies only reassociate the original maps; no final homology square or
new model-equivalence construction is supplied. -/
def successive_original_model_square
    {K K' L L' M M' : HomologicalComplex C c}
    (e : HomotopyEquiv K L) (e' : HomotopyEquiv K' L')
    (d : HomotopyEquiv L M) (d' : HomotopyEquiv L' M')
    (a : K ⟶ K') (b : L ⟶ L') (z : M ⟶ M')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom))
    (k : Homotopy (d.hom ≫ z) (b ≫ d'.hom)) :
    Homotopy ((e.trans d).hom ≫ z) (a ≫ (e'.trans d').hom) :=
  (Homotopy.ofEq (Category.assoc e.hom d.hom z)).trans
    ((k.compLeft e.hom).trans
      ((Homotopy.ofEq (Category.assoc e.hom b d'.hom).symm).trans
        ((h.compRight d'.hom).trans
          (Homotopy.ofEq (Category.assoc a e'.hom d'.hom)))))

section Sequences

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (S M N : ShortComplex (HomologicalComplex C c))
  (e₁ : HomotopyEquiv S.X₁ M.X₁) (e₂ : HomotopyEquiv S.X₂ M.X₂)
  (e₃ : HomotopyEquiv S.X₃ M.X₃)
  (h₁₂ : Homotopy (e₁.hom ≫ M.f) (S.f ≫ e₂.hom))
  (h₂₃ : Homotopy (e₂.hom ≫ M.g) (S.g ≫ e₃.hom))
  (d₁ : HomotopyEquiv M.X₁ N.X₁) (d₂ : HomotopyEquiv M.X₂ N.X₂)
  (d₃ : HomotopyEquiv M.X₃ N.X₃)
  (k₁₂ : Homotopy (d₁.hom ≫ N.f) (M.f ≫ d₂.hom))
  (k₂₃ : Homotopy (d₂.hom ≫ N.g) (M.g ≫ d₃.hom))
  (F : C ⥤ D) [F.Additive] (i : ι)

/-- The image-homology sequence Iso of the actual transitive models is the
composition of the two original native model sequence Isos. Both final source
homotopies are constructed from the original stages; no composite reader Iso
or coefficient-preservation premise is introduced. -/
theorem imageHomologySequence_successive_models :
    imageHomologySequenceModelIso S N (e₁.trans d₁) (e₂.trans d₂) (e₃.trans d₃)
      (successive_original_model_square e₁ e₂ d₁ d₂ S.f M.f N.f h₁₂ k₁₂)
      (successive_original_model_square e₂ e₃ d₂ d₃ S.g M.g N.g h₂₃ k₂₃) F i =
    imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i ≪≫
      imageHomologySequenceModelIso M N d₁ d₂ d₃ k₁₂ k₂₃ F i := by
  apply Iso.ext
  apply ShortComplex.Hom.ext
  · exact successive_model_hom F e₁ d₁ i
  · exact successive_model_hom F e₂ d₂ i
  · exact successive_model_hom F e₃ d₃ i

/-- The actual forward native model-sequence map reads the two original
stages in their stated order. The native transitive equivalences retain both
original chain maps, and the source homotopies are the composed original data. -/
@[reassoc]
theorem imageHomologySequence_successive_models_hom :
    (imageHomologySequenceModelIso S N (e₁.trans d₁) (e₂.trans d₂) (e₃.trans d₃)
      (successive_original_model_square e₁ e₂ d₁ d₂ S.f M.f N.f h₁₂ k₁₂)
      (successive_original_model_square e₂ e₃ d₂ d₃ S.g M.g N.g h₂₃ k₂₃) F i).hom =
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).hom ≫
      (imageHomologySequenceModelIso M N d₁ d₂ d₃ k₁₂ k₂₃ F i).hom :=
  congrArg Iso.hom (imageHomologySequence_successive_models
    S M N e₁ e₂ e₃ h₁₂ h₂₃ d₁ d₂ d₃ k₁₂ k₂₃ F i)

/-- The native inverse of two successive actual model-sequence maps has
reverse stage order. It is determined by the native composed sequence Iso,
without an inverse-chain-square or exact coefficient assumption. -/
@[reassoc]
theorem imageHomologySequence_successive_models_inv :
    (imageHomologySequenceModelIso S N (e₁.trans d₁) (e₂.trans d₂) (e₃.trans d₃)
      (successive_original_model_square e₁ e₂ d₁ d₂ S.f M.f N.f h₁₂ k₁₂)
      (successive_original_model_square e₂ e₃ d₂ d₃ S.g M.g N.g h₂₃ k₂₃) F i).inv =
    (imageHomologySequenceModelIso M N d₁ d₂ d₃ k₁₂ k₂₃ F i).inv ≫
      (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).inv :=
  congrArg Iso.inv (imageHomologySequence_successive_models
    S M N e₁ e₂ e₃ h₁₂ h₂₃ d₁ d₂ d₃ k₁₂ k₂₃ F i)

end Sequences

end HomologicalComplex.NativeHomotopyModels
