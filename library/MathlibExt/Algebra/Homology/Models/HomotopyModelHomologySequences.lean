/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyEquivWeakSourceSquares
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Actual image-homology sequences under weak homotopy-model squares

An original short complex of complexes and its retained-model short complex
carry three supplied homotopy equivalences and original chain homotopies on the
two source-map squares. Arbitrary additive coefficients give native homology
Isos on the three vertices. Native ShortComplex.isoMk assembles them into the
actual image-homology sequence Iso.

Exactness of the coefficient-image homology sequence is detected on its actual
model sequence. This is a local image-homology test: it does not assert that
the coefficient preserves exactness of original complexes or original homology.
No expected sequence Iso, projective model or additional comparison factory is used.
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
  (F : C ⥤ D) [F.Additive] (i : ι)

/-- The actual three native image-model homology Isos assemble into the
original image-homology sequence Iso. Both source-map squares are earned from
the supplied original chain homotopies, with arbitrary shape and additive
coefficient; no exactness or expected sequence comparison is a premise. -/
def imageHomologySequenceModelIso :
    S.map (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) ≅
      M.map (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) :=
  ShortComplex.isoMk ((F.mapHomotopyEquiv e₁).toHomologyIso i)
    ((F.mapHomotopyEquiv e₂).toHomologyIso i) ((F.mapHomotopyEquiv e₃).toHomologyIso i)
    (by exact weak_source_hom F e₁ e₂ i S.f M.f h₁₂)
    (by exact weak_source_hom F e₂ e₃ i S.g M.g h₂₃)

/-- The first sequence component is the native homology map of the actual
coefficient image of the original first model projection. The consumer sequence
Iso retains this native map, instead of introducing a new homology reader. -/
theorem imageHomologySequenceModelIso_hom_first :
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).hom.τ₁ =
      homologyMap ((F.mapHomologicalComplex c).map e₁.hom) i := rfl

/-- The middle sequence component is the original second model projection in
coefficient-image homology. Its invertibility comes from the actual mapped
HomotopyEquiv and requires no projectivity of the coefficient image. -/
theorem imageHomologySequenceModelIso_hom_middle :
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).hom.τ₂ =
      homologyMap ((F.mapHomologicalComplex c).map e₂.hom) i := rfl

/-- The last sequence component is the homology map of the actual original
third model projection after coefficients. All three components have the same
native producer, with no separate invertibility or exactness premise. -/
theorem imageHomologySequenceModelIso_hom_last :
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).hom.τ₃ =
      homologyMap ((F.mapHomologicalComplex c).map e₃.hom) i := rfl

/-- The inverse middle sequence component is the actual native image of the
original retained-model inclusion. It is the inverse earned from the supplied
homotopy equivalence, without a compatible inverse chain square as an input. -/
theorem imageHomologySequenceModelIso_inv_middle :
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).inv.τ₂ =
      homologyMap ((F.mapHomologicalComplex c).map e₂.inv) i := rfl

/-- Exactness of the original coefficient-image homology sequence is detected
on the actual retained-model image sequence. The native sequence Iso and its
original source-map squares transport exactness; this does not assume or assert
that the arbitrary additive coefficient preserves exactness of complexes. -/
theorem imageHomologySequence_exact_iff :
    (S.map (F.mapHomologicalComplex c ⋙ homologyFunctor D c i)).Exact ↔
      (M.map (F.mapHomologicalComplex c ⋙ homologyFunctor D c i)).Exact :=
  ShortComplex.exact_iff_of_iso (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i)

/-- Exactness together with monicity of the first image-homology map is tested
on the actual retained-model sequence. Both properties are transported through
native model components; coefficient reflection, flatness and an expected
kernel comparison Iso are absent from the hypotheses. -/
theorem imageHomologySequence_exact_mono_iff :
    (S.map (F.mapHomologicalComplex c ⋙ homologyFunctor D c i)).Exact ∧
      Mono (homologyMap ((F.mapHomologicalComplex c).map S.f) i) ↔
    (M.map (F.mapHomologicalComplex c ⋙ homologyFunctor D c i)).Exact ∧
      Mono (homologyMap ((F.mapHomologicalComplex c).map M.f) i) :=
  ShortComplex.exact_and_mono_f_iff_of_iso
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i)

end HomologicalComplex.NativeHomotopyModels
