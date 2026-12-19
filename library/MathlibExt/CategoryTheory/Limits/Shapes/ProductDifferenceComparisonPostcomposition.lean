/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Preserves.Shapes.ReindexedProductDifference
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Postcomposition of native product-difference comparisons

The native product comparison gives an actual square from the mapped
original difference to the difference of the mapped factors. Its kernel
and cokernel maps compose under a second target functor. These equations
need the displayed products and kernels or cokernels, not preservation
of those constructions. Preservation is used only by later isomorphism laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u₁ u₂ u₃ v₁ v₂ v₃ w

namespace CategoryTheory.Limits.Pi

open CategoryTheory CategoryTheory.Limits

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]
  {α : Type w}

/-- For the displayed original δ and additive H, the kernel comparison
map followed by the actual target kernel inclusion equals the original
mapped-difference kernel inclusion followed by the product comparison. -/
@[reassoc]
lemma productDifferenceKernelMap_ι (H : C ⥤ D) [H.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a)
    [HasKernel (H.map (reindexedDifference X r b))]
    [HasKernel (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)))] :
    kernel.map _ _ (piComparison H X) (piComparison H X)
        (piComparison_reindexedDifference H X r b) ≫
        kernel.ι (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a))) =
      kernel.ι (H.map (reindexedDifference X r b)) ≫ piComparison H X := by
  simp only [kernel.map, kernel.lift_ι]

/-- For the same δ,H, precomposing the cokernel map with the original
mapped-difference projection yields the product comparison followed by
the target difference projection. This fixes the actual quotient-class direction. -/
@[reassoc]
lemma π_productDifferenceCokernelMap (H : C ⥤ D) [H.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a)
    [HasCokernel (H.map (reindexedDifference X r b))]
    [HasCokernel (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)))] :
    cokernel.π (H.map (reindexedDifference X r b)) ≫
        cokernel.map _ _ (piComparison H X) (piComparison H X)
          (piComparison_reindexedDifference H X r b) =
      piComparison H X ≫
        cokernel.π (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a))) := by
  simp only [cokernel.map, cokernel.π_desc]

/-- Let f : A ⟶ B in C, and let additive H : C ⥤ D and G : D ⥤ E
have the displayed three kernels. The native comparison for H ⋙ G is
G's image of H's comparison followed by G's comparison at H(f).
This is an equality of actual maps and needs no kernel preservation. -/
lemma kernelComparison_postcomposition {A B : C} (f : A ⟶ B)
    (H : C ⥤ D) [H.Additive] (G : D ⥤ E) [G.Additive]
    [HasKernel f] [HasKernel (H.map f)] [HasKernel (G.map (H.map f))] :
    kernelComparison f (H ⋙ G) =
      G.map (kernelComparison f H) ≫ kernelComparison (H.map f) G := by
  apply (cancel_mono (kernel.ι _)).1
  rw [kernelComparison_comp_ι, Category.assoc, kernelComparison_comp_ι,
    ← G.map_comp, kernelComparison_comp_ι]
  rfl

/-- With the same original f and additive H,G, the native cokernel
comparison for H ⋙ G factors in the dual direction: G's comparison at
H(f), then G's image of H's comparison. Only the three actual cokernels
are required; no coefficient exactness or flatness is an input. -/
lemma cokernelComparison_postcomposition {A B : C} (f : A ⟶ B)
    (H : C ⥤ D) [H.Additive] (G : D ⥤ E) [G.Additive]
    [HasCokernel f] [HasCokernel (H.map f)] [HasCokernel (G.map (H.map f))] :
    cokernelComparison f (H ⋙ G) =
      cokernelComparison (H.map f) G ≫ G.map (cokernelComparison f H) := by
  apply (cancel_epi (cokernel.π _)).1
  rw [π_comp_cokernelComparison, ← Category.assoc, π_comp_cokernelComparison,
    ← G.map_comp, π_comp_cokernelComparison]
  rfl

/-- Let δ be the original difference of X,r,b, and δ_H and δ_GH the
differences after additive H and G. The native kernel map for the product
comparison of H ⋙ G agrees with applying G to the H square, then using
G's native kernel comparison and the product square on H(X). Only the
listed products and kernels are required. -/
lemma productDifferenceKernelMap_postcomposition
    (H : C ⥤ D) [H.Additive] (G : D ⥤ E) [G.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [HasProduct (fun a => G.obj (H.obj (X a)))]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a)
    [HasKernel (H.map (reindexedDifference X r b))]
    [HasKernel (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)))]
    [HasKernel (G.map (H.map (reindexedDifference X r b)))]
    [HasKernel (G.map
      (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a))))]
    [HasKernel (reindexedDifference (fun a => G.obj (H.obj (X a))) r
      (fun a => G.map (H.map (b a))))] :
    kernelComparison (H.map (reindexedDifference X r b)) G ≫
        kernel.map _ _ (piComparison (H ⋙ G) X) (piComparison (H ⋙ G) X)
          (piComparison_reindexedDifference (H ⋙ G) X r b) =
      G.map (kernel.map _ _ (piComparison H X) (piComparison H X)
          (piComparison_reindexedDifference H X r b)) ≫
        kernelComparison
          (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a))) G ≫
        kernel.map _ _ (piComparison G (fun a => H.obj (X a)))
          (piComparison G (fun a => H.obj (X a)))
          (piComparison_reindexedDifference G (fun a => H.obj (X a)) r
            (fun a => H.map (b a))) := by
  have h := kernelComparison_comp_kernel_map
    (H.map (reindexedDifference X r b)) G
    (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)))
    (piComparison H X) (piComparison H X)
    (piComparison_reindexedDifference H X r b)
  have hp := congrArg (fun f => f ≫
    kernel.map _ _ (piComparison G (fun a => H.obj (X a)))
      (piComparison G (fun a => H.obj (X a)))
      (piComparison_reindexedDifference G (fun a => H.obj (X a)) r
        (fun a => H.map (b a)))) h
  have hm :
      kernel.map _ _ (G.map (piComparison H X)) (G.map (piComparison H X))
          (by rw [← G.map_comp, piComparison_reindexedDifference H X r b, G.map_comp]) ≫
          kernel.map _ _ (piComparison G (fun a => H.obj (X a)))
            (piComparison G (fun a => H.obj (X a)))
            (piComparison_reindexedDifference G (fun a => H.obj (X a)) r
              (fun a => H.map (b a))) =
        kernel.map _ _ (piComparison (H ⋙ G) X) (piComparison (H ⋙ G) X)
          (piComparison_reindexedDifference (H ⋙ G) X r b) := by
    apply (cancel_mono (kernel.ι _)).1
    simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
    rw [piComparison_comp_functor]
  rw [Category.assoc, hm] at hp
  simpa only [Category.assoc] using hp


/-- For the original X,r,b and additive H,G, the native cokernel map of
G applied to the H product square commutes with G's cokernel comparison.
Appending the original product square on H(X) keeps the same equality
in E. No product or cokernel preservation is required for this diagram. -/
lemma productDifferenceCokernelMap_postcomposition
    (H : C ⥤ D) [H.Additive] (G : D ⥤ E) [G.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [HasProduct (fun a => G.obj (H.obj (X a)))]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a)
    [HasCokernel (H.map (reindexedDifference X r b))]
    [HasCokernel (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)))]
    [HasCokernel (G.map (H.map (reindexedDifference X r b)))]
    [HasCokernel (G.map
      (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a))))]
    [HasCokernel (reindexedDifference (fun a => G.obj (H.obj (X a))) r
      (fun a => G.map (H.map (b a))))] :
    cokernel.map _ _ (G.map (piComparison H X)) (G.map (piComparison H X))
        (by rw [← G.map_comp, piComparison_reindexedDifference H X r b, G.map_comp]) ≫
        cokernelComparison
          (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a))) G ≫
        cokernel.map _ _ (piComparison G (fun a => H.obj (X a)))
          (piComparison G (fun a => H.obj (X a)))
          (piComparison_reindexedDifference G (fun a => H.obj (X a)) r
            (fun a => H.map (b a))) =
      cokernelComparison (H.map (reindexedDifference X r b)) G ≫
        G.map (cokernel.map _ _ (piComparison H X) (piComparison H X)
          (piComparison_reindexedDifference H X r b)) ≫
        cokernel.map _ _ (piComparison G (fun a => H.obj (X a)))
          (piComparison G (fun a => H.obj (X a)))
          (piComparison_reindexedDifference G (fun a => H.obj (X a)) r
            (fun a => H.map (b a))) := by
  rw [← Category.assoc, cokernel_map_comp_cokernelComparison, Category.assoc]

end CategoryTheory.Limits.Pi
