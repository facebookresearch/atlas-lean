/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompNaturality

/-!
# Identity and composition for kernel-composition maps

Compatible squares on two composable morphisms induce a map of their
three-kernel short complexes. These maps preserve identities and ordered
composition. The proofs use the native kernel inclusions, so no epimorphism
or short-exactness hypothesis is needed for the coherence laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Ordered composition of two commuting squares is a commuting square. -/
lemma kernelCompSquare_comp
    {X Y X' Y' X'' Y'' : C}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {a' : X' ⟶ X''} {b' : Y' ⟶ Y''}
    (hf : f ≫ b = a ≫ f') (hf' : f' ≫ b' = a' ≫ f'') :
    f ≫ (b ≫ b') = (a ≫ a') ≫ f'' := by
  calc
    _ = (f ≫ b) ≫ b' := (Category.assoc _ _ _).symm
    _ = (a ≫ f') ≫ b' := congrArg (fun h => h ≫ b') hf
    _ = a ≫ (f' ≫ b') := Category.assoc _ _ _
    _ = a ≫ (a' ≫ f'') := congrArg (fun h => a ≫ h) hf'
    _ = _ := (Category.assoc _ _ _).symm

/-- Identity squares induce the identity of the three-kernel short complex. -/
@[simp]
lemma kernelCompShortComplexMap_id {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernelCompShortComplexMap (f := f) (g := g) (f' := f) (g' := g)
      (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp) =
      𝟙 (kernelCompShortComplex f g) := by
  apply ShortComplex.Hom.ext <;>
    simp [kernelCompShortComplexMap, kernel.map_id]

/-- Composing compatible pairs of squares composes their induced kernel maps. -/
lemma kernelCompShortComplexMap_comp
    {X Y Z X' Y' Z' X'' Y'' Z'' : C}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {f'' : X'' ⟶ Y''} {g'' : Y'' ⟶ Z''}
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (c' : Z' ⟶ Z'')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g')
    (hf' : f' ≫ b' = a' ≫ f'') (hg' : g' ≫ c' = b' ≫ g'') :
    kernelCompShortComplexMap a b c hf hg ≫
        kernelCompShortComplexMap a' b' c' hf' hg' =
      kernelCompShortComplexMap (a ≫ a') (b ≫ b') (c ≫ c')
        (kernelCompSquare_comp hf hf') (kernelCompSquare_comp hg hg') := by
  apply ShortComplex.Hom.ext
  · apply (cancel_mono (kernel.ι f'')).mp
    simp [kernelCompShortComplexMap, kernel.map, Category.assoc]
  · apply (cancel_mono (kernel.ι (f'' ≫ g''))).mp
    simp [kernelCompShortComplexMap, kernel.map, Category.assoc]
  · apply (cancel_mono (kernel.ι g'')).mp
    simp [kernelCompShortComplexMap, kernel.map, Category.assoc]

end CategoryTheory
