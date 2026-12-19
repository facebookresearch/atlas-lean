/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ProductComparisonDifferenceDefectNaturality

/-!
# Composition on actual product-comparison difference defects

The native maps of product-comparison kernels and cokernels are functorial
under original family maps and coefficient transformations. Their composite
maps retain both original endpoints. These laws make the previously proven
difference naturality usable in diagrams without rebuilding kernel lifts
or cokernel descents.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Limits.Pi

open CategoryTheory CategoryTheory.Limits

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] {α : Type w}

/-- Let H be additive and a : X → Y, a' : Y → Z original family maps.
The native maps of product-comparison kernels compose to the map of
aᵢ ≫ a'ᵢ. Only the actual products and three comparison kernels are
required; no coefficient faithfulness or preservation premise is used. -/
lemma productComparisonKernel_source_map_comp
    (H : C ⥤ D) [H.Additive] (X Y Z : α → C)
    [HasProduct X] [HasProduct Y] [HasProduct Z]
    [HasProduct (fun i => H.obj (X i))] [HasProduct (fun i => H.obj (Y i))]
    [HasProduct (fun i => H.obj (Z i))]
    [HasKernel (piComparison H X)] [HasKernel (piComparison H Y)]
    [HasKernel (piComparison H Z)] (a : ∀ i, X i ⟶ Y i) (a' : ∀ i, Y i ⟶ Z i) :
    kernel.map _ _ (H.map (Pi.map a)) (Pi.map (fun i => H.map (a i)))
        (piComparison_map H X Y a).symm ≫
        kernel.map _ _ (H.map (Pi.map a')) (Pi.map (fun i => H.map (a' i)))
          (piComparison_map H Y Z a').symm =
      kernel.map _ _ (H.map (Pi.map (fun i => a i ≫ a' i)))
        (Pi.map (fun i => H.map (a i ≫ a' i)))
        (piComparison_map H X Z (fun i => a i ≫ a' i)).symm := by
  apply (cancel_mono (kernel.ι _)).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
  rw [← H.map_comp, Pi.map_comp_map]

/-- In the same X,Y,Z,H context, the native quotient defect maps
compose through the actual product maps of H(a) and H(a'). The result
is the quotient map of the original composite aᵢ ≫ a'ᵢ. -/
lemma productComparisonCokernel_source_map_comp
    (H : C ⥤ D) [H.Additive] (X Y Z : α → C)
    [HasProduct X] [HasProduct Y] [HasProduct Z]
    [HasProduct (fun i => H.obj (X i))] [HasProduct (fun i => H.obj (Y i))]
    [HasProduct (fun i => H.obj (Z i))]
    [HasCokernel (piComparison H X)] [HasCokernel (piComparison H Y)]
    [HasCokernel (piComparison H Z)] (a : ∀ i, X i ⟶ Y i) (a' : ∀ i, Y i ⟶ Z i) :
    cokernel.map _ _ (H.map (Pi.map a)) (Pi.map (fun i => H.map (a i)))
        (piComparison_map H X Y a).symm ≫
        cokernel.map _ _ (H.map (Pi.map a')) (Pi.map (fun i => H.map (a' i)))
          (piComparison_map H Y Z a').symm =
      cokernel.map _ _ (H.map (Pi.map (fun i => a i ≫ a' i)))
        (Pi.map (fun i => H.map (a i ≫ a' i)))
        (piComparison_map H X Z (fun i => a i ≫ a' i)).symm := by
  apply (cancel_epi (cokernel.π _)).1
  simp only [Category.assoc, cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]
  have hm : Pi.map (fun i => H.map (a i)) ≫ Pi.map (fun i => H.map (a' i)) =
      Pi.map (fun i => H.map (a i ≫ a' i)) := by
    rw [Pi.map_comp_map]
    simp only [H.map_comp]
  have ht := congrArg (fun f => f ≫ cokernel.π (piComparison H Z)) hm
  simpa only [Category.assoc] using ht

/-- Let η : H → G and θ : G → L be original natural coefficient maps.
The native product-comparison kernel maps compose to the map of η≫θ.
The source endpoint is their component at ∏X; the target endpoint is
the product of their original components, with no inverse assumed. -/
lemma productComparisonKernel_coefficient_map_comp
    (H G L : C ⥤ D) [H.Additive] [G.Additive] [L.Additive]
    (η : H ⟶ G) (θ : G ⟶ L) (X : α → C) [HasProduct X]
    [HasProduct (fun i => H.obj (X i))] [HasProduct (fun i => G.obj (X i))]
    [HasProduct (fun i => L.obj (X i))]
    [HasKernel (piComparison H X)] [HasKernel (piComparison G X)]
    [HasKernel (piComparison L X)] :
    kernel.map _ _ (η.app (∏ᶜ X)) (Pi.map (fun i => η.app (X i)))
        (piComparison_natTrans η X).symm ≫
        kernel.map _ _ (θ.app (∏ᶜ X)) (Pi.map (fun i => θ.app (X i)))
          (piComparison_natTrans θ X).symm =
      kernel.map _ _ ((η ≫ θ).app (∏ᶜ X)) (Pi.map (fun i => (η ≫ θ).app (X i)))
        (piComparison_natTrans (η ≫ θ) X).symm := by
  apply (cancel_mono (kernel.ι _)).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc, NatTrans.comp_app]

/-- The dual actual quotient-defect maps of η and θ also compose to
the map of η≫θ. Its right endpoint is the product of the original
coefficient components; the native quotient projections detect this law. -/
lemma productComparisonCokernel_coefficient_map_comp
    (H G L : C ⥤ D) [H.Additive] [G.Additive] [L.Additive]
    (η : H ⟶ G) (θ : G ⟶ L) (X : α → C) [HasProduct X]
    [HasProduct (fun i => H.obj (X i))] [HasProduct (fun i => G.obj (X i))]
    [HasProduct (fun i => L.obj (X i))]
    [HasCokernel (piComparison H X)] [HasCokernel (piComparison G X)]
    [HasCokernel (piComparison L X)] :
    cokernel.map _ _ (η.app (∏ᶜ X)) (Pi.map (fun i => η.app (X i)))
        (piComparison_natTrans η X).symm ≫
        cokernel.map _ _ (θ.app (∏ᶜ X)) (Pi.map (fun i => θ.app (X i)))
          (piComparison_natTrans θ X).symm =
      cokernel.map _ _ ((η ≫ θ).app (∏ᶜ X)) (Pi.map (fun i => (η ≫ θ).app (X i)))
        (piComparison_natTrans (η ≫ θ) X).symm := by
  apply (cancel_epi (cokernel.π _)).1
  simp only [Category.assoc, cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc,
    NatTrans.comp_app]
  have hm := Pi.map_comp_map (fun i => η.app (X i)) (fun i => θ.app (X i))
  have ht := congrArg (fun f => f ≫ cokernel.π (piComparison L X)) hm
  simpa only [Category.assoc] using ht

end CategoryTheory.Limits.Pi
