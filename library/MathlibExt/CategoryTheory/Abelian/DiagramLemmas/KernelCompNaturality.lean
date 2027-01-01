/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompShortExact

/-!
# Naturality of the original kernel-composition short complex

Two compatible squares on f and g induce the three actual native kernel
maps. Their inclusion characteristics give the two short-complex squares.
The original object maps and their ordered composition are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z X' Y' Z' : C}
  {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

/-- The two original commuting squares give the square on the original composite. -/
lemma kernelCompCompositeSquare (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (f ≫ g) ≫ c = a ≫ (f' ≫ g') := by
  calc
    _ = f ≫ (g ≫ c) := Category.assoc _ _ _
    _ = f ≫ (b ≫ g') := congrArg (fun h => f ≫ h) hg
    _ = (f ≫ b) ≫ g' := (Category.assoc _ _ _).symm
    _ = (a ≫ f') ≫ g' := congrArg (fun h => h ≫ g') hf
    _ = _ := Category.assoc _ _ _

/-- Compatible original squares induce the actual morphism of the three-kernel short complexes. -/
def kernelCompShortComplexMap (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    kernelCompShortComplex f g ⟶ kernelCompShortComplex f' g' where
  τ₁ := kernel.map f f' a b hf
  τ₂ := kernel.map (f ≫ g) (f' ≫ g') a c (kernelCompCompositeSquare a b c hf hg)
  τ₃ := kernel.map g g' b c hg
  comm₁₂ := by
    apply (cancel_mono (kernel.ι (f' ≫ g'))).mp
    simp [kernelCompShortComplex, kernel.map, Category.assoc]
  comm₂₃ := by
    apply (cancel_mono (kernel.ι g')).mp
    simp [kernelCompShortComplex, kernel.map, Category.assoc, hf]

/-- The first component is the original square's actual kernel map. -/
@[simp]
lemma kernelCompShortComplexMap_τ₁ (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (kernelCompShortComplexMap a b c hf hg).τ₁ = kernel.map f f' a b hf := rfl

/-- The middle component is the actual kernel map of the original composite square. -/
@[simp]
lemma kernelCompShortComplexMap_τ₂ (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (kernelCompShortComplexMap a b c hf hg).τ₂ =
      kernel.map (f ≫ g) (f' ≫ g') a c (kernelCompCompositeSquare a b c hf hg) := rfl

/-- The third component is the original second square's actual kernel map. -/
@[simp]
lemma kernelCompShortComplexMap_τ₃ (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (kernelCompShortComplexMap a b c hf hg).τ₃ = kernel.map g g' b c hg := rfl

/-- The first component retains the original source-object map after the kernel inclusion. -/
@[reassoc]
lemma kernelCompShortComplexMap_τ₁_ι (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (kernelCompShortComplexMap a b c hf hg).τ₁ ≫ kernel.ι f' = kernel.ι f ≫ a := by
  simp [kernelCompShortComplexMap, kernel.map]

/-- The middle component retains the original source-object map for the composite kernel. -/
@[reassoc]
lemma kernelCompShortComplexMap_τ₂_ι (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (kernelCompShortComplexMap a b c hf hg).τ₂ ≫ kernel.ι (f' ≫ g') =
      kernel.ι (f ≫ g) ≫ a := by
  simp [kernelCompShortComplexMap, kernel.map]

/-- The third component retains the original middle-object map after the kernel inclusion. -/
@[reassoc]
lemma kernelCompShortComplexMap_τ₃_ι (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (kernelCompShortComplexMap a b c hf hg).τ₃ ≫ kernel.ι g' = kernel.ι g ≫ b := by
  simp [kernelCompShortComplexMap, kernel.map]

end CategoryTheory
