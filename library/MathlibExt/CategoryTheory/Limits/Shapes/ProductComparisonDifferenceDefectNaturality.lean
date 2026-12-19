/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ProductDifferenceComparisonKernelStability

/-!
# Source and coefficient naturality of product-comparison difference defects

Original bond-intertwining maps act on the native product-comparison
kernel and cokernel. Their difference endomorphisms commute with the
actual induced source maps. A natural coefficient transformation gives
the corresponding defect maps without invertibility assumptions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Limits.Pi

open CategoryTheory CategoryTheory.Limits

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] {α : Type w}

/-- Let a : X → Y intertwine the original bonds bX,bY over r, and let
H be additive. The native map of product-comparison kernels commutes
with their original difference endomorphisms. The only compatibility
input is the primitive coordinate bond equation bXᵢ ≫ aᵢ = a_rᵢ ≫ bYᵢ. -/
lemma productComparisonKernelDifference_source_naturality
    (H : C ⥤ D) [H.Additive] (X Y : α → C)
    [HasProduct X] [HasProduct Y]
    [HasProduct (fun i => H.obj (X i))] [HasProduct (fun i => H.obj (Y i))]
    [HasKernel (piComparison H X)] [HasKernel (piComparison H Y)]
    (r : α → α) (bX : ∀ i, X (r i) ⟶ X i) (bY : ∀ i, Y (r i) ⟶ Y i)
    (a : ∀ i, X i ⟶ Y i) (ha : ∀ i, bX i ≫ a i = a (r i) ≫ bY i) :
    productComparisonKernelDifference H X r bX ≫
        kernel.map _ _ (H.map (Pi.map a)) (Pi.map (fun i => H.map (a i)))
          (piComparison_map H X Y a).symm =
      kernel.map _ _ (H.map (Pi.map a)) (Pi.map (fun i => H.map (a i)))
          (piComparison_map H X Y a).symm ≫
        productComparisonKernelDifference H Y r bY := by
  apply (cancel_mono (kernel.ι _)).1
  simp only [Category.assoc, kernel.map, productComparisonKernelDifference,
    kernel.lift_ι, kernel.lift_ι_assoc]
  rw [← H.map_comp, reindexedDifference_map X Y r bX bY a ha, H.map_comp] <;>
    simp only [Category.assoc]

/-- The same original source/bond square gives naturality on the actual
cokernel defect of product comparison. Its quotient difference uses the
target δ_H, and the native source map uses the mapped coordinate aᵢ. -/
lemma productComparisonCokernelDifference_source_naturality
    (H : C ⥤ D) [H.Additive] (X Y : α → C)
    [HasProduct X] [HasProduct Y]
    [HasProduct (fun i => H.obj (X i))] [HasProduct (fun i => H.obj (Y i))]
    [HasCokernel (piComparison H X)] [HasCokernel (piComparison H Y)]
    (r : α → α) (bX : ∀ i, X (r i) ⟶ X i) (bY : ∀ i, Y (r i) ⟶ Y i)
    (a : ∀ i, X i ⟶ Y i) (ha : ∀ i, bX i ≫ a i = a (r i) ≫ bY i) :
    productComparisonCokernelDifference H X r bX ≫
        cokernel.map _ _ (H.map (Pi.map a)) (Pi.map (fun i => H.map (a i)))
          (piComparison_map H X Y a).symm =
      cokernel.map _ _ (H.map (Pi.map a)) (Pi.map (fun i => H.map (a i)))
          (piComparison_map H X Y a).symm ≫
        productComparisonCokernelDifference H Y r bY := by
  apply (cancel_epi (cokernel.π _)).1
  simp only [Category.assoc, cokernel.map, productComparisonCokernelDifference,
    cokernel.π_desc, cokernel.π_desc_assoc]
  have h := reindexedDifference_map (fun i => H.obj (X i)) (fun i => H.obj (Y i)) r
    (fun i => H.map (bX i)) (fun i => H.map (bY i)) (fun i => H.map (a i))
    (fun i => by rw [← H.map_comp, ha i, H.map_comp])
  have ht := congrArg (fun f => f ≫ cokernel.π (piComparison H Y)) h
  simpa only [Category.assoc] using ht

/-- Let η : H ⟶ G be an original natural coefficient map. Its component
on the product and its coordinate product map give a native square of
product comparisons. The resulting kernel-defect maps commute with the
actual differences, using naturality of η rather than an outcome equation. -/
lemma productComparisonKernelDifference_coefficient_naturality
    (H G : C ⥤ D) [H.Additive] [G.Additive] (η : H ⟶ G)
    (X : α → C) [HasProduct X]
    [HasProduct (fun i => H.obj (X i))] [HasProduct (fun i => G.obj (X i))]
    [HasKernel (piComparison H X)] [HasKernel (piComparison G X)]
    (r : α → α) (b : ∀ i, X (r i) ⟶ X i) :
    productComparisonKernelDifference H X r b ≫
        kernel.map _ _ (η.app (∏ᶜ X)) (Pi.map (fun i => η.app (X i)))
          (piComparison_natTrans η X).symm =
      kernel.map _ _ (η.app (∏ᶜ X)) (Pi.map (fun i => η.app (X i)))
          (piComparison_natTrans η X).symm ≫
        productComparisonKernelDifference G X r b := by
  apply (cancel_mono (kernel.ι _)).1
  simp only [Category.assoc, kernel.map, productComparisonKernelDifference,
    kernel.lift_ι, kernel.lift_ι_assoc]
  rw [η.naturality] <;> simp only [Category.assoc]

/-- For the same original η and X,r,b, the actual quotient defects of
product comparison also intertwine their differences. The target action
is the original mapped-family difference, and native coefficient naturality
provides its commuting equation without assuming any coefficient inverse. -/
lemma productComparisonCokernelDifference_coefficient_naturality
    (H G : C ⥤ D) [H.Additive] [G.Additive] (η : H ⟶ G)
    (X : α → C) [HasProduct X]
    [HasProduct (fun i => H.obj (X i))] [HasProduct (fun i => G.obj (X i))]
    [HasCokernel (piComparison H X)] [HasCokernel (piComparison G X)]
    (r : α → α) (b : ∀ i, X (r i) ⟶ X i) :
    productComparisonCokernelDifference H X r b ≫
        cokernel.map _ _ (η.app (∏ᶜ X)) (Pi.map (fun i => η.app (X i)))
          (piComparison_natTrans η X).symm =
      cokernel.map _ _ (η.app (∏ᶜ X)) (Pi.map (fun i => η.app (X i)))
          (piComparison_natTrans η X).symm ≫
        productComparisonCokernelDifference G X r b := by
  apply (cancel_epi (cokernel.π _)).1
  simp only [Category.assoc, cokernel.map, productComparisonCokernelDifference,
    cokernel.π_desc, cokernel.π_desc_assoc]
  have ht := congrArg (fun f => f ≫ cokernel.π (piComparison G X))
    (reindexedDifference_natTrans η X r b)
  simpa only [Category.assoc] using ht

end CategoryTheory.Limits.Pi
