/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ProductComparisonDifferenceDefectNaturality

/-!
# Postcomposition of the original product-comparison defect

For H : C ⥤ D and G : D ⥤ E, the actual product comparison of H ⋙ G
factors as G(π_H) followed by π_G. This gives a source square from
G(π_H) to π_GH with right endpoint π_G. Kernel and cokernel functors
carry the actual difference endomorphisms through that square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u₁ u₂ u₃ v₁ v₂ v₃ w

namespace CategoryTheory.Limits.Pi

open CategoryTheory CategoryTheory.Limits

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] {α : Type w}

/-- Let X be an original family with all three actual products, and
H,G additive. The native kernel map from ker G(π_H) to ker π_GH uses
identity on G(H(∏X)) and π_G on G(∏H(X)). Its defining square follows
from the published exact product-comparison composition law. -/
def productComparisonKernelPostMap
    (H : C ⥤ D) [H.Additive] (G : D ⥤ E) [G.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [HasProduct (fun a => G.obj (H.obj (X a)))]
    [HasKernel (G.map (piComparison H X))] [HasKernel (piComparison (H ⋙ G) X)] :
    kernel (G.map (piComparison H X)) ⟶ kernel (piComparison (H ⋙ G) X) :=
  kernel.map _ _ (𝟙 _) (piComparison G (fun a => H.obj (X a)))
    (by rw [← piComparison_comp_functor, Category.id_comp])

/-- The original postcomposition kernel map has inclusion equal to the
inclusion of ker G(π_H). Its identity source endpoint therefore gives
a canonical inclusion of the first-stage defect into the composite defect. -/
@[reassoc]
lemma productComparisonKernelPostMap_ι
    (H : C ⥤ D) [H.Additive] (G : D ⥤ E) [G.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [HasProduct (fun a => G.obj (H.obj (X a)))]
    [HasKernel (G.map (piComparison H X))] [HasKernel (piComparison (H ⋙ G) X)] :
    productComparisonKernelPostMap H G X ≫ kernel.ι (piComparison (H ⋙ G) X) =
      kernel.ι (G.map (piComparison H X)) := by
  simp only [productComparisonKernelPostMap, kernel.map, kernel.lift_ι, Category.comp_id]

/-- The same actual postcomposition square induces the quotient map
coker G(π_H) → coker π_GH. Its right endpoint is π_G, retaining the
second-stage product comparison rather than an expected inverse. -/
def productComparisonCokernelPostMap
    (H : C ⥤ D) [H.Additive] (G : D ⥤ E) [G.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [HasProduct (fun a => G.obj (H.obj (X a)))]
    [HasCokernel (G.map (piComparison H X))] [HasCokernel (piComparison (H ⋙ G) X)] :
    cokernel (G.map (piComparison H X)) ⟶ cokernel (piComparison (H ⋙ G) X) :=
  cokernel.map _ _ (𝟙 _) (piComparison G (fun a => H.obj (X a)))
    (by rw [← piComparison_comp_functor, Category.id_comp])

/-- The original quotient projection followed by the postcomposition
defect map equals π_G followed by the composite quotient projection.
This gives the literal map on classes and detects an omitted π_G endpoint. -/
@[reassoc]
lemma π_productComparisonCokernelPostMap
    (H : C ⥤ D) [H.Additive] (G : D ⥤ E) [G.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [HasProduct (fun a => G.obj (H.obj (X a)))]
    [HasCokernel (G.map (piComparison H X))] [HasCokernel (piComparison (H ⋙ G) X)] :
    cokernel.π (G.map (piComparison H X)) ≫ productComparisonCokernelPostMap H G X =
      piComparison G (fun a => H.obj (X a)) ≫ cokernel.π (piComparison (H ⋙ G) X) := by
  simp only [productComparisonCokernelPostMap, cokernel.map, cokernel.π_desc]

/-- The native postcomposition kernel defect map is always monic: its
composition with the composite defect inclusion is the original kernel
inclusion, which is monic. This does not require product preservation by
H or G, nor preservation of the first-stage defect kernel. -/
lemma productComparisonKernelPostMap_mono
    (H : C ⥤ D) [H.Additive] (G : D ⥤ E) [G.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [HasProduct (fun a => G.obj (H.obj (X a)))]
    [HasKernel (G.map (piComparison H X))] [HasKernel (piComparison (H ⋙ G) X)] :
    Mono (productComparisonKernelPostMap H G X) := by
  refine ⟨?_⟩
  intro Z a b h
  apply (cancel_mono (kernel.ι (G.map (piComparison H X)))).1
  have hi := congrArg (fun f => f ≫ kernel.ι (piComparison (H ⋙ G) X)) h
  simpa only [Category.assoc, productComparisonKernelPostMap_ι] using hi

/-- For the original X,r,b and additive H,G, the first-stage product
comparison defect is acted on by G(Hδ). Its native map into the
composite defect commutes with the actual composite difference action.
The map is obtained from the original product factorization, without
preservation of products or comparison-defect kernels. -/
lemma productComparisonKernelPostMap_difference
    (H : C ⥤ D) [H.Additive] (G : D ⥤ E) [G.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [HasProduct (fun a => G.obj (H.obj (X a)))]
    [HasKernel (G.map (piComparison H X))] [HasKernel (piComparison (H ⋙ G) X)]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a) :
    kernel.map _ _ (G.map (H.map (reindexedDifference X r b)))
        (G.map (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a))))
        (by rw [← G.map_comp, ← piComparison_reindexedDifference H X r b, G.map_comp]) ≫
        productComparisonKernelPostMap H G X =
      productComparisonKernelPostMap H G X ≫
        productComparisonKernelDifference (H ⋙ G) X r b := by
  apply (cancel_mono (kernel.ι _)).1
  simp only [Category.assoc, productComparisonKernelPostMap_ι,
    productComparisonKernelPostMap_ι_assoc, productComparisonKernelDifference_ι,
    kernel.map, kernel.lift_ι, kernel.lift_ι_assoc] <;> rfl

/-- The native quotient defect postcomposition map commutes with the
mapped first-stage difference and the original composite difference.
The right endpoint π_G is essential: its published product-difference
square supplies the actual commuting equation on quotient classes. -/
lemma productComparisonCokernelPostMap_difference
    (H : C ⥤ D) [H.Additive] (G : D ⥤ E) [G.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [HasProduct (fun a => G.obj (H.obj (X a)))]
    [HasCokernel (G.map (piComparison H X))] [HasCokernel (piComparison (H ⋙ G) X)]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a) :
    cokernel.map _ _ (G.map (H.map (reindexedDifference X r b)))
        (G.map (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a))))
        (by rw [← G.map_comp, ← piComparison_reindexedDifference H X r b, G.map_comp]) ≫
        productComparisonCokernelPostMap H G X =
      productComparisonCokernelPostMap H G X ≫
        productComparisonCokernelDifference (H ⋙ G) X r b := by
  apply (cancel_epi (cokernel.π _)).1
  simp only [Category.assoc, π_productComparisonCokernelPostMap,
    π_productComparisonCokernelPostMap_assoc, π_productComparisonCokernelDifference,
    π_productComparisonCokernelDifference_assoc, cokernel.map,
    cokernel.π_desc, cokernel.π_desc_assoc]
  have ht := congrArg (fun f => f ≫ cokernel.π (piComparison (H ⋙ G) X))
    (piComparison_reindexedDifference G (fun a => H.obj (X a)) r
      (fun a => H.map (b a)))
  simpa only [Category.assoc] using ht

end CategoryTheory.Limits.Pi
