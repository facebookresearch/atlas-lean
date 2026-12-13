/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainShortComplexAugmentation
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic.NormNum

/-!
# Degree-zero coaugmentation rows of a nonzero integer diagram

Apply the degree-zero single-complex functor to `ℤ → ℤ² → ℤ`, with first-coordinate
inclusion and second-coordinate projection. The three identity coaugmentations satisfy
the actual squares. Their combined degree-zero row is mono and exact, and its middle
component carries the nonzero element `(2,5)` to `(2,5)`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace CochainCoaugmentationRowZeroTests

private abbrev C := ModuleCat ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev Z₂ := ModuleCat.of ℤ (ℤ × ℤ)
private def f : Z ⟶ Z₂ := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
private def g : Z₂ ⟶ Z := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
private abbrev S := ShortComplex.mk f g (by ext x; rfl)
private abbrev P := S.map (CochainComplex.single₀ C)
private abbrev ι₁ : (CochainComplex.single₀ C).obj S.X₁ ⟶ P.X₁ := 𝟙 _
private abbrev ι₂ : (CochainComplex.single₀ C).obj S.X₂ ⟶ P.X₂ := 𝟙 _
private abbrev ι₃ : (CochainComplex.single₀ C).obj S.X₃ ⟶ P.X₃ := 𝟙 _

private lemma first_square : ι₁.f 0 ≫ P.f.f 0 = S.f ≫ ι₂.f 0 := by
  simp only [HomologicalComplex.id_f, Category.id_comp, Category.comp_id]
  rfl

private lemma second_square : ι₂.f 0 ≫ P.g.f 0 = S.g ≫ ι₃.f 0 := by
  simp only [HomologicalComplex.id_f, Category.id_comp, Category.comp_id]
  rfl

private abbrev η :=
  ShortComplex.cochainFlipCoaugmentation ι₁ ι₂ ι₃ first_square second_square

example : Mono (η.f 0) :=
  ShortComplex.cochainFlipCoaugmentation_mono ι₁ ι₂ ι₃ first_square second_square

example : (ShortComplex.mk (η.f 0) (P.flip.d 0 1)
    (by rw [HomologicalComplex.Hom.comm, HomologicalComplex.single_obj_d, zero_comp])).Exact :=
  ShortComplex.cochainFlipCoaugmentation_exact ι₁ ι₂ ι₃ first_square second_square

example : (η.f 0).τ₂ ((2 : ℤ), (5 : ℤ)) = (2, 5) := by
  rw [ShortComplex.cochainFlipCoaugmentation_f_zero]
  rfl

example : (η.f 0).τ₂ ((2 : ℤ), (5 : ℤ)) ≠ 0 := by
  rw [ShortComplex.cochainFlipCoaugmentation_f_zero]
  change ((2 : ℤ), (5 : ℤ)) ≠ (0, 0)
  intro h
  have hx := congrArg Prod.fst h
  norm_num at hx

end CochainCoaugmentationRowZeroTests
