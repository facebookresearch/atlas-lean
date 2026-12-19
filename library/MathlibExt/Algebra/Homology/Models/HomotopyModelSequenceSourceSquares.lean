/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyModelHomologySequences

/-!
# Original source squares of actual model homology sequences

Original morphisms of short complexes carry three supplied chain homotopies
relating their source and retained-model transformations. Native image-model
homology Isos give forward and inverse squares of the actual image sequences.
Mixed coefficient transport acts on the original vertex complexes before the
second coefficient's source maps, retaining all three original components.

The coefficient functors are arbitrary additive functors, and the original
sequence squares are actual chain homotopies. Neither a desired homology square
nor exactness or a comparison-Iso premise is supplied.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S M T N : ShortComplex (HomologicalComplex C c))
  (e₁ : HomotopyEquiv S.X₁ M.X₁) (e₂ : HomotopyEquiv S.X₂ M.X₂)
  (e₃ : HomotopyEquiv S.X₃ M.X₃)
  (h₁₂ : Homotopy (e₁.hom ≫ M.f) (S.f ≫ e₂.hom))
  (h₂₃ : Homotopy (e₂.hom ≫ M.g) (S.g ≫ e₃.hom))
  (d₁ : HomotopyEquiv T.X₁ N.X₁) (d₂ : HomotopyEquiv T.X₂ N.X₂)
  (d₃ : HomotopyEquiv T.X₃ N.X₃)
  (k₁₂ : Homotopy (d₁.hom ≫ N.f) (T.f ≫ d₂.hom))
  (k₂₃ : Homotopy (d₂.hom ≫ N.g) (T.g ≫ d₃.hom))
  (F : C ⥤ D) [F.Additive] (i : ι)

/-- Actual original source morphisms of the two model sequences give their
forward image-homology rectangle. Three original vertex chain homotopies earn
the component squares, and native model Isos retain the actual projections;
no desired sequence rectangle or coefficient-exactness hypothesis is assumed. -/
theorem imageHomologySequence_source_hom (a : S ⟶ T) (b : M ⟶ N)
    (q₁ : Homotopy (e₁.hom ≫ b.τ₁) (a.τ₁ ≫ d₁.hom))
    (q₂ : Homotopy (e₂.hom ≫ b.τ₂) (a.τ₂ ≫ d₂.hom))
    (q₃ : Homotopy (e₃.hom ≫ b.τ₃) (a.τ₃ ≫ d₃.hom)) :
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).hom ≫
      (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapShortComplex.map b =
    (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapShortComplex.map a ≫
      (imageHomologySequenceModelIso T N d₁ d₂ d₃ k₁₂ k₂₃ F i).hom := by
  apply ShortComplex.Hom.ext
  · exact weak_source_hom F e₁ d₁ i a.τ₁ b.τ₁ q₁
  · exact weak_source_hom F e₂ d₂ i a.τ₂ b.τ₂ q₂
  · exact weak_source_hom F e₃ d₃ i a.τ₃ b.τ₃ q₃

/-- The same original source morphisms give the inverse model-sequence
rectangle. Native inverse model maps are determined by the supplied homotopy
equivalences; cancellation derives the inverse component order without
additional inverse chain-square or coefficient-reflection assumptions. -/
theorem imageHomologySequence_source_inv (a : S ⟶ T) (b : M ⟶ N)
    (q₁ : Homotopy (e₁.hom ≫ b.τ₁) (a.τ₁ ≫ d₁.hom))
    (q₂ : Homotopy (e₂.hom ≫ b.τ₂) (a.τ₂ ≫ d₂.hom))
    (q₃ : Homotopy (e₃.hom ≫ b.τ₃) (a.τ₃ ≫ d₃.hom)) :
    (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapShortComplex.map b ≫
      (imageHomologySequenceModelIso T N d₁ d₂ d₃ k₁₂ k₂₃ F i).inv =
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).inv ≫
      (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapShortComplex.map a := by
  apply ShortComplex.Hom.ext
  · exact weak_source_inv F e₁ d₁ i a.τ₁ b.τ₁ q₁
  · exact weak_source_inv F e₂ d₂ i a.τ₂ b.τ₂ q₂
  · exact weak_source_inv F e₃ d₃ i a.τ₃ b.τ₃ q₃

section MixedCoefficient

variable (G : C ⥤ D) [G.Additive]

/-- An arbitrary coefficient transformation followed by the second
coefficient's original source map gives the forward mixed sequence rectangle.
The original chain homotopies and native component model Isos prove the three
squares, retaining noninvertible transformations and unrestricted complex shapes. -/
theorem imageHomologySequence_mixed_source_hom (τ : F ⟶ G) (a : S ⟶ T) (b : M ⟶ N)
    (q₁ : Homotopy (e₁.hom ≫ b.τ₁) (a.τ₁ ≫ d₁.hom))
    (q₂ : Homotopy (e₂.hom ≫ b.τ₂) (a.τ₂ ≫ d₂.hom))
    (q₃ : Homotopy (e₃.hom ≫ b.τ₃) (a.τ₃ ≫ d₃.hom)) :
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).hom ≫
      M.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
        (G.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapShortComplex.map b =
    S.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
      (G.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapShortComplex.map a ≫
        (imageHomologySequenceModelIso T N d₁ d₂ d₃ k₁₂ k₂₃ G i).hom := by
  apply ShortComplex.Hom.ext
  · exact mixed_weak_source_hom F e₁ d₁ i G τ a.τ₁ b.τ₁ q₁
  · exact mixed_weak_source_hom F e₂ d₂ i G τ a.τ₂ b.τ₂ q₂
  · exact mixed_weak_source_hom F e₃ d₃ i G τ a.τ₃ b.τ₃ q₃

/-- The inverse mixed rectangle has the original coefficient-before-source
order on the retained model and the native inverse model on the source side.
Only the three original chain homotopies are supplied, with no inverse-square,
flatness, exactness or expected homology-comparison premise. -/
theorem imageHomologySequence_mixed_source_inv (τ : F ⟶ G) (a : S ⟶ T) (b : M ⟶ N)
    (q₁ : Homotopy (e₁.hom ≫ b.τ₁) (a.τ₁ ≫ d₁.hom))
    (q₂ : Homotopy (e₂.hom ≫ b.τ₂) (a.τ₂ ≫ d₂.hom))
    (q₃ : Homotopy (e₃.hom ≫ b.τ₃) (a.τ₃ ≫ d₃.hom)) :
    M.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
      (G.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapShortComplex.map b ≫
        (imageHomologySequenceModelIso T N d₁ d₂ d₃ k₁₂ k₂₃ G i).inv =
    (imageHomologySequenceModelIso S M e₁ e₂ e₃ h₁₂ h₂₃ F i).inv ≫
      S.mapNatTrans (whiskerRight (τ.mapHomologicalComplex c) (homologyFunctor D c i)) ≫
        (G.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapShortComplex.map a := by
  apply ShortComplex.Hom.ext
  · exact mixed_weak_source_inv F e₁ d₁ i G τ a.τ₁ b.τ₁ q₁
  · exact mixed_weak_source_inv F e₂ d₂ i G τ a.τ₂ b.τ₂ q₂
  · exact mixed_weak_source_inv F e₃ d₃ i G τ a.τ₃ b.τ₃ q₃

end MixedCoefficient

end HomologicalComplex.NativeHomotopyModels
