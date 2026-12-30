/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.SequenceCoefficients

/-!
# Morphisms of the cofiber short exact sequence

A commuting square of integer chain maps induces the native map of homotopy
cofibers. Its inclusion coordinates are the two component maps of the square.
The first-projection formula supplies the map of complete short exact sequences,
whose last component is the preceding-degree source map. Identity and composition
laws retain the order of the given arrow squares.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B A' B' A'' B'' : ChainComplex C ℤ}
  (φ : A ⟶ B) (ψ : A' ⟶ B') (χ : A'' ⟶ B'')

/-- A map of arrow sources induces the preceding-degree map of their signed shifts. -/
def sourceShiftMap (a : A ⟶ A') : cofiberShift A ⟶ cofiberShift A' where
  f i := a.f (i - 1)
  comm' i j _ := by
    change a.f (i - 1) ≫ (-A'.d (i - 1) (j - 1)) =
      (-A.d (i - 1) (j - 1)) ≫ a.f (j - 1)
    rw [Preadditive.comp_neg, Preadditive.neg_comp, a.comm]

/-- The native cofiber map preserves the last-map inclusion square. -/
@[reassoc]
theorem inr_mapArrowHom (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    cofiberInr φ ≫ homotopyCofiber.mapArrowHom φ ψ
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a =
      a.right ≫ cofiberInr ψ := by
  exact homotopyCofiber.inr_desc _ _ _

/-- The preceding source component maps the first cofiber inclusion. -/
@[reassoc]
theorem inlX_mapArrowHom_f (a : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ℤ) :
    homotopyCofiber.inlX φ (i - 1) i (by simp [ComplexShape.down_Rel]) ≫
        (homotopyCofiber.mapArrowHom φ ψ
          (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a).f i =
      a.left.f (i - 1) ≫
        homotopyCofiber.inlX ψ (i - 1) i (by simp [ComplexShape.down_Rel]) := by
  simp [homotopyCofiber.mapArrowHom, homotopyCofiber.inlX_desc_f,
    homotopyCofiber.inrCompHomotopy_hom]

/-- The target component maps the second cofiber inclusion. -/
@[reassoc]
theorem inrX_mapArrowHom_f (a : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ℤ) :
    homotopyCofiber.inrX φ i ≫
        (homotopyCofiber.mapArrowHom φ ψ
          (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a).f i =
      a.right.f i ≫ homotopyCofiber.inrX ψ i := by
  exact homotopyCofiber.inrX_desc_f _ _ _ _

/-- The first-projection square retains the preceding-degree source component. -/
@[reassoc]
theorem mapArrowHom_f_fstX (a : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ℤ) :
    (homotopyCofiber.mapArrowHom φ ψ
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a).f i ≫
      homotopyCofiber.fstX ψ i (i - 1) (by simp [ComplexShape.down_Rel]) =
    homotopyCofiber.fstX φ i (i - 1) (by simp [ComplexShape.down_Rel]) ≫
      a.left.f (i - 1) := by
  apply homotopyCofiber.ext_from_X φ (i - 1) i (by simp [ComplexShape.down_Rel])
  · rw [← Category.assoc, inlX_mapArrowHom_f, Category.assoc,
      homotopyCofiber.inlX_fstX, ← Category.assoc, homotopyCofiber.inlX_fstX]
    let f : A.X (i - 1) ⟶ A'.X (i - 1) := a.left.f (i - 1)
    change f ≫ 𝟙 (A'.X (i - 1)) = 𝟙 (A.X (i - 1)) ≫ f
    exact (Category.comp_id f).trans (Category.id_comp f).symm
  · rw [← Category.assoc, inrX_mapArrowHom_f, Category.assoc,
      homotopyCofiber.inrX_fstX, Limits.comp_zero, ← Category.assoc,
      homotopyCofiber.inrX_fstX, Limits.zero_comp]

/-- A commuting arrow square gives a morphism of complete cofiber sequences. -/
def sequenceMap (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    cofiberSequence φ ⟶ cofiberSequence ψ where
  τ₁ := a.right
  τ₂ := homotopyCofiber.mapArrowHom φ ψ
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a
  τ₃ := sourceShiftMap a.left
  comm₁₂ := (inr_mapArrowHom φ ψ a).symm
  comm₂₃ := by
    refine HomologicalComplex.hom_ext _ _ ?_
    intro i
    change
      (homotopyCofiber.mapArrowHom φ ψ
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a).f i ≫
          homotopyCofiber.fstX ψ i (i - 1) (by simp [ComplexShape.down_Rel]) =
        homotopyCofiber.fstX φ i (i - 1) (by simp [ComplexShape.down_Rel]) ≫
          a.left.f (i - 1)
    exact mapArrowHom_f_fstX φ ψ a i

/-- The sequence map retains the target map as its first component. -/
@[simp]
theorem sequenceMap_τ₁ (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    (sequenceMap φ ψ a).τ₁ = a.right := by
  rfl

/-- Its last component retains the source map in the preceding degree. -/
@[simp]
theorem sequenceMap_τ₃_f (a : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ℤ) :
    (sequenceMap φ ψ a).τ₃.f i = a.left.f (i - 1) := by
  change (sourceShiftMap a.left).f i = a.left.f (i - 1)
  rfl

/-- The identity arrow square acts identically on its complete cofiber sequence. -/
@[simp]
theorem sequenceMap_id : sequenceMap φ φ (𝟙 (Arrow.mk φ)) = 𝟙 (cofiberSequence φ) := by
  apply ShortComplex.Hom.ext
  · rfl
  · exact homotopyCofiber.mapArrowHom_id _ _
  · refine HomologicalComplex.hom_ext _ _ ?_
    intro i
    change 𝟙 (A.X (i - 1)) = 𝟙 (A.X (i - 1))
    rfl

/-- Complete sequence maps compose in the original arrow-square order. -/
theorem sequenceMap_comp (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (b : Arrow.mk ψ ⟶ Arrow.mk χ) :
    sequenceMap φ χ (a ≫ b) = sequenceMap φ ψ a ≫ sequenceMap ψ χ b := by
  apply ShortComplex.Hom.ext
  · rfl
  · exact homotopyCofiber.mapArrowHom_comp _ _ _ _ a b
  · refine HomologicalComplex.hom_ext _ _ ?_
    intro i
    let f : A.X (i - 1) ⟶ A'.X (i - 1) := a.left.f (i - 1)
    let g : A'.X (i - 1) ⟶ A''.X (i - 1) := b.left.f (i - 1)
    change f ≫ g = f ≫ g
    rfl

end HomologicalComplex.CofiberCoefficients
