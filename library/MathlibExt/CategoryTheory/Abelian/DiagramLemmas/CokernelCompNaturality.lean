/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompShortExact
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompFunctoriality

/-!
# Naturality of the native cokernel-composition row

The existing cokernel-composition row consists of the last three terms of the
native six-term sequence. Original pairs of commuting squares give maps of these
rows. Their quotient characteristics, identity law and composition law retain
the ordered original maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

section Characteristics

variable {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The first native cokernel-row map follows the original second map on quotient classes. -/
@[reassoc]
lemma cokernelCompShortComplex_f_π :
    cokernel.π f ≫ (cokernelCompShortComplex f g).f = g ≫ cokernel.π (f ≫ g) := by
  simp [cokernelCompShortComplex, cokernel.map]

/-- The second native cokernel-row map retains the original final quotient class. -/
@[reassoc]
lemma cokernelCompShortComplex_g_π :
    cokernel.π (f ≫ g) ≫ (cokernelCompShortComplex f g).g = cokernel.π g := by
  simp [cokernelCompShortComplex, cokernel.map]

end Characteristics

section Maps

variable {X Y Z X' Y' Z' : C}
  {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

/-- The three original component maps induce a morphism of native cokernel rows. -/
def cokernelCompShortComplexMap (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    cokernelCompShortComplex f g ⟶ cokernelCompShortComplex f' g' where
  τ₁ := cokernel.map f f' a b hf
  τ₂ := cokernel.map (f ≫ g) (f' ≫ g') a c (kernelCompCompositeSquare a b c hf hg)
  τ₃ := cokernel.map g g' b c hg
  comm₁₂ := by
    apply (cancel_epi (cokernel.π f)).mp
    calc
      _ = (b ≫ cokernel.π f') ≫ (cokernelCompShortComplex f' g').f := by
        simp [cokernel.map, ← Category.assoc]
      _ = b ≫ (g' ≫ cokernel.π (f' ≫ g')) := by
        rw [Category.assoc, cokernelCompShortComplex_f_π]
      _ = (b ≫ g') ≫ cokernel.π (f' ≫ g') := (Category.assoc _ _ _).symm
      _ = (g ≫ c) ≫ cokernel.π (f' ≫ g') := by rw [hg]
      _ = g ≫ (c ≫ cokernel.π (f' ≫ g')) := Category.assoc _ _ _
      _ = g ≫ (cokernel.π (f ≫ g) ≫
          cokernel.map (f ≫ g) (f' ≫ g') a c (kernelCompCompositeSquare a b c hf hg)) := by
        simp [cokernel.map]
      _ = _ := by
        symm
        rw [← Category.assoc, cokernelCompShortComplex_f_π, Category.assoc]
  comm₂₃ := by
    apply (cancel_epi (cokernel.π (f ≫ g))).mp
    simp [cokernelCompShortComplex, cokernel.map, Category.assoc]

/-- First component of the row morphism is the original native cokernel map. -/
@[simp]
lemma cokernelCompShortComplexMap_τ₁ (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (cokernelCompShortComplexMap a b c hf hg).τ₁ = cokernel.map f f' a b hf := rfl

/-- Middle component of the row morphism retains the original composite square. -/
@[simp]
lemma cokernelCompShortComplexMap_τ₂ (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (cokernelCompShortComplexMap a b c hf hg).τ₂ =
      cokernel.map (f ≫ g) (f' ≫ g') a c (kernelCompCompositeSquare a b c hf hg) := rfl

/-- Third component of the row morphism is the original native cokernel map. -/
@[simp]
lemma cokernelCompShortComplexMap_τ₃ (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (cokernelCompShortComplexMap a b c hf hg).τ₃ = cokernel.map g g' b c hg := rfl

/-- The first quotient characteristic retains the original middle component map. -/
@[reassoc]
lemma cokernelCompShortComplexMap_π_τ₁ (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    cokernel.π f ≫ (cokernelCompShortComplexMap a b c hf hg).τ₁ = b ≫ cokernel.π f' := by
  simp [cokernelCompShortComplexMap, cokernel.map]

/-- The middle quotient characteristic retains the original final component map. -/
@[reassoc]
lemma cokernelCompShortComplexMap_π_τ₂ (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    cokernel.π (f ≫ g) ≫ (cokernelCompShortComplexMap a b c hf hg).τ₂ =
      c ≫ cokernel.π (f' ≫ g') := by
  simp [cokernelCompShortComplexMap, cokernel.map]

/-- The last quotient characteristic retains the original final component map. -/
@[reassoc]
lemma cokernelCompShortComplexMap_π_τ₃ (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    cokernel.π g ≫ (cokernelCompShortComplexMap a b c hf hg).τ₃ = c ≫ cokernel.π g' := by
  simp [cokernelCompShortComplexMap, cokernel.map]

end Maps

/-- Identity component maps give the identity of the original cokernel row. -/
lemma cokernelCompShortComplexMap_id {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernelCompShortComplexMap (f := f) (g := g) (f' := f) (g' := g)
      (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp) = 𝟙 (cokernelCompShortComplex f g) := by
  apply ShortComplex.Hom.ext
  · apply (cancel_epi (cokernel.π f)).mp
    simp [cokernelCompShortComplexMap, cokernel.map]
  · apply (cancel_epi (cokernel.π (f ≫ g))).mp
    simp [cokernelCompShortComplexMap, cokernel.map]
  · apply (cancel_epi (cokernel.π g)).mp
    simp [cokernelCompShortComplexMap, cokernel.map]

/-- Composition of cokernel-row morphisms retains the ordered component composites. -/
lemma cokernelCompShortComplexMap_comp
    {X Y Z X' Y' Z' X'' Y'' Z'' : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {f'' : X'' ⟶ Y''} {g'' : Y'' ⟶ Z''}
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (c' : Z' ⟶ Z'')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g')
    (hf' : f' ≫ b' = a' ≫ f'') (hg' : g' ≫ c' = b' ≫ g'') :
    cokernelCompShortComplexMap a b c hf hg ≫ cokernelCompShortComplexMap a' b' c' hf' hg' =
      cokernelCompShortComplexMap (a ≫ a') (b ≫ b') (c ≫ c')
        (kernelCompSquare_comp hf hf') (kernelCompSquare_comp hg hg') := by
  apply ShortComplex.Hom.ext
  · apply (cancel_epi (cokernel.π f)).mp
    simp [cokernelCompShortComplexMap, cokernel.map, Category.assoc]
  · apply (cancel_epi (cokernel.π (f ≫ g))).mp
    simp [cokernelCompShortComplexMap, cokernel.map, Category.assoc]
  · apply (cancel_epi (cokernel.π g)).mp
    simp [cokernelCompShortComplexMap, cokernel.map, Category.assoc]

end CategoryTheory
