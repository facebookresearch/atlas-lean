/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelCompExactness
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-!
# Functoriality of the actual native six-term sequence

Original pairs of commuting squares act on all six native kernel and cokernel
objects. The native connecting map retains its negative sign. Native homMk
assembles the six original component maps and five adjacent squares; identity
and composition use the original kernel and cokernel row laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

section Maps

variable {X Y Z X' Y' Z' : C}
  {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

/-- Original squares give a morphism of the entire actual native six-term sequence. -/
def kernelCokernelCompSequenceMap (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    kernelCokernelCompSequence f g ⟶ kernelCokernelCompSequence f' g' :=
  ComposableArrows.homMk₅
    (f := kernelCokernelCompSequence f g)
    (g := kernelCokernelCompSequence f' g')
    (kernelCompShortComplexMap a b c hf hg).τ₁
    (kernelCompShortComplexMap a b c hf hg).τ₂
    (kernelCompShortComplexMap a b c hf hg).τ₃
    (cokernelCompShortComplexMap a b c hf hg).τ₁
    (cokernelCompShortComplexMap a b c hf hg).τ₂
    (cokernelCompShortComplexMap a b c hf hg).τ₃
    (by
      change (kernelCompShortComplex f g).f ≫ (kernelCompShortComplexMap a b c hf hg).τ₂ =
        (kernelCompShortComplexMap a b c hf hg).τ₁ ≫ (kernelCompShortComplex f' g').f
      exact (kernelCompShortComplexMap a b c hf hg).comm₁₂.symm)
    (by
      change (kernelCompShortComplex f g).g ≫ (kernelCompShortComplexMap a b c hf hg).τ₃ =
        (kernelCompShortComplexMap a b c hf hg).τ₂ ≫ (kernelCompShortComplex f' g').g
      exact (kernelCompShortComplexMap a b c hf hg).comm₂₃.symm)
    (by
      change kernelCokernelCompSequence.δ f g ≫ cokernel.map f f' a b hf =
        kernel.map g g' b c hg ≫ kernelCokernelCompSequence.δ f' g'
      exact (kernelCokernelCompSequence_delta_naturality f g a b c hf hg).symm)
    (by
      change (cokernelCompShortComplex f g).f ≫ (cokernelCompShortComplexMap a b c hf hg).τ₂ =
        (cokernelCompShortComplexMap a b c hf hg).τ₁ ≫ (cokernelCompShortComplex f' g').f
      exact (cokernelCompShortComplexMap a b c hf hg).comm₁₂.symm)
    (by
      change (cokernelCompShortComplex f g).g ≫ (cokernelCompShortComplexMap a b c hf hg).τ₃ =
        (cokernelCompShortComplexMap a b c hf hg).τ₂ ≫ (cokernelCompShortComplex f' g').g
      exact (cokernelCompShortComplexMap a b c hf hg).comm₂₃.symm)

/-- The six dependent components are the actual original kernel and cokernel maps. -/
def kernelCokernelCompSequenceMapApp (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') (i : Fin 6) :
    (kernelCokernelCompSequence f g).obj i ⟶ (kernelCokernelCompSequence f' g').obj i :=
  (kernelCokernelCompSequenceMap (f := f) (g := g) (f' := f') (g' := g')
    a b c hf hg).app i

/-- Every component of the native sequence morphism is its displayed original component. -/
@[simp]
lemma kernelCokernelCompSequenceMap_app (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') (i : Fin 6) :
    (kernelCokernelCompSequenceMap (f := f) (g := g) (f' := f') (g' := g')
      a b c hf hg).app i =
      kernelCokernelCompSequenceMapApp (f := f) (g := g) (f' := f') (g' := g')
        a b c hf hg i := rfl

end Maps

/-- Identity original component maps give the identity of the actual six-term sequence. -/
lemma kernelCokernelCompSequenceMap_id {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernelCokernelCompSequenceMap (f := f) (g := g) (f' := f) (g' := g)
      (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp) = 𝟙 (kernelCokernelCompSequence f g) := by
  let kernelMap :=
    kernelCompShortComplexMap (f := f) (g := g) (f' := f) (g' := g)
      (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp)
  let cokernelMap :=
    cokernelCompShortComplexMap (f := f) (g := g) (f' := f) (g' := g)
      (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp)
  have kernel_id : kernelMap = 𝟙 (kernelCompShortComplex f g) :=
    kernelCompShortComplexMap_id f g
  have cokernel_id : cokernelMap = 𝟙 (cokernelCompShortComplex f g) :=
    cokernelCompShortComplexMap_id f g
  apply ComposableArrows.hom_ext₅
  · change kernelMap.τ₁ = ShortComplex.Hom.τ₁ (𝟙 (kernelCompShortComplex f g))
    exact congrArg (fun φ : kernelCompShortComplex f g ⟶ kernelCompShortComplex f g => φ.τ₁)
      kernel_id
  · change kernelMap.τ₂ = ShortComplex.Hom.τ₂ (𝟙 (kernelCompShortComplex f g))
    exact congrArg (fun φ : kernelCompShortComplex f g ⟶ kernelCompShortComplex f g => φ.τ₂)
      kernel_id
  · change kernelMap.τ₃ = ShortComplex.Hom.τ₃ (𝟙 (kernelCompShortComplex f g))
    exact congrArg (fun φ : kernelCompShortComplex f g ⟶ kernelCompShortComplex f g => φ.τ₃)
      kernel_id
  · change cokernelMap.τ₁ = ShortComplex.Hom.τ₁ (𝟙 (cokernelCompShortComplex f g))
    exact congrArg (fun φ : cokernelCompShortComplex f g ⟶ cokernelCompShortComplex f g => φ.τ₁)
      cokernel_id
  · change cokernelMap.τ₂ = ShortComplex.Hom.τ₂ (𝟙 (cokernelCompShortComplex f g))
    exact congrArg (fun φ : cokernelCompShortComplex f g ⟶ cokernelCompShortComplex f g => φ.τ₂)
      cokernel_id
  · change cokernelMap.τ₃ = ShortComplex.Hom.τ₃ (𝟙 (cokernelCompShortComplex f g))
    exact congrArg (fun φ : cokernelCompShortComplex f g ⟶ cokernelCompShortComplex f g => φ.τ₃)
      cokernel_id

/-- Composition of entire native sequence morphisms retains the original ordered composites. -/
lemma kernelCokernelCompSequenceMap_comp
    {X Y Z X' Y' Z' X'' Y'' Z'' : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {f'' : X'' ⟶ Y''} {g'' : Y'' ⟶ Z''}
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (c' : Z' ⟶ Z'')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g')
    (hf' : f' ≫ b' = a' ≫ f'') (hg' : g' ≫ c' = b' ≫ g'') :
    kernelCokernelCompSequenceMap a b c hf hg ≫ kernelCokernelCompSequenceMap a' b' c' hf' hg' =
      kernelCokernelCompSequenceMap (a ≫ a') (b ≫ b') (c ≫ c')
        (kernelCompSquare_comp hf hf') (kernelCompSquare_comp hg hg') := by
  let kernelMap₁ := kernelCompShortComplexMap a b c hf hg
  let kernelMap₂ := kernelCompShortComplexMap a' b' c' hf' hg'
  let kernelComposite :=
    kernelCompShortComplexMap (a ≫ a') (b ≫ b') (c ≫ c')
      (kernelCompSquare_comp hf hf') (kernelCompSquare_comp hg hg')
  let cokernelMap₁ := cokernelCompShortComplexMap a b c hf hg
  let cokernelMap₂ := cokernelCompShortComplexMap a' b' c' hf' hg'
  let cokernelComposite :=
    cokernelCompShortComplexMap (a ≫ a') (b ≫ b') (c ≫ c')
      (kernelCompSquare_comp hf hf') (kernelCompSquare_comp hg hg')
  have kernel_comp : kernelMap₁ ≫ kernelMap₂ = kernelComposite :=
    kernelCompShortComplexMap_comp a b c a' b' c' hf hg hf' hg'
  have cokernel_comp : cokernelMap₁ ≫ cokernelMap₂ = cokernelComposite :=
    cokernelCompShortComplexMap_comp a b c a' b' c' hf hg hf' hg'
  apply ComposableArrows.hom_ext₅
  · change (kernelMap₁ ≫ kernelMap₂).τ₁ = kernelComposite.τ₁
    exact congrArg (fun φ : kernelCompShortComplex f g ⟶ kernelCompShortComplex f'' g'' => φ.τ₁)
      kernel_comp
  · change (kernelMap₁ ≫ kernelMap₂).τ₂ = kernelComposite.τ₂
    exact congrArg (fun φ : kernelCompShortComplex f g ⟶ kernelCompShortComplex f'' g'' => φ.τ₂)
      kernel_comp
  · change (kernelMap₁ ≫ kernelMap₂).τ₃ = kernelComposite.τ₃
    exact congrArg (fun φ : kernelCompShortComplex f g ⟶ kernelCompShortComplex f'' g'' => φ.τ₃)
      kernel_comp
  · change (cokernelMap₁ ≫ cokernelMap₂).τ₁ = cokernelComposite.τ₁
    exact congrArg (fun φ : cokernelCompShortComplex f g ⟶ cokernelCompShortComplex f'' g'' => φ.τ₁)
      cokernel_comp
  · change (cokernelMap₁ ≫ cokernelMap₂).τ₂ = cokernelComposite.τ₂
    exact congrArg (fun φ : cokernelCompShortComplex f g ⟶ cokernelCompShortComplex f'' g'' => φ.τ₂)
      cokernel_comp
  · change (cokernelMap₁ ≫ cokernelMap₂).τ₃ = cokernelComposite.τ₃
    exact congrArg (fun φ : cokernelCompShortComplex f g ⟶ cokernelCompShortComplex f'' g'' => φ.τ₃)
      cokernel_comp

end CategoryTheory
