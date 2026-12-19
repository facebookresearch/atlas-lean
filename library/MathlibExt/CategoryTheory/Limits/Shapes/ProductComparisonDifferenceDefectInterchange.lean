/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ProductComparisonDifferenceDefectComposition

/-!
# Interchange of original source and coefficient product-defect maps

An original family map a : X → Y and a natural coefficient map η : H → G
give two routes through the actual product-comparison kernel and quotient
defects. Native product naturality and coefficient naturality make the
routes equal. No expected commuting defect square is used as a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Limits.Pi

open CategoryTheory CategoryTheory.Limits

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] {α : Type w}

/-- Let a : X → Y be an original family map and η : H → G an original
coefficient transformation. On the actual product-comparison kernels,
source-then-coefficient equals coefficient-then-source. The primitive
η-naturality at Pi.map a proves this, with no extra defect equation. -/
lemma productComparisonKernel_source_coefficient_interchange
    (H G : C ⥤ D) [H.Additive] [G.Additive] (η : H ⟶ G)
    (X Y : α → C) [HasProduct X] [HasProduct Y]
    [HasProduct (fun i => H.obj (X i))] [HasProduct (fun i => H.obj (Y i))]
    [HasProduct (fun i => G.obj (X i))] [HasProduct (fun i => G.obj (Y i))]
    [HasKernel (piComparison H X)] [HasKernel (piComparison H Y)]
    [HasKernel (piComparison G X)] [HasKernel (piComparison G Y)]
    (a : ∀ i, X i ⟶ Y i) :
    kernel.map _ _ (H.map (Pi.map a)) (Pi.map (fun i => H.map (a i)))
        (piComparison_map H X Y a).symm ≫
        kernel.map _ _ (η.app (∏ᶜ Y)) (Pi.map (fun i => η.app (Y i)))
          (piComparison_natTrans η Y).symm =
      kernel.map _ _ (η.app (∏ᶜ X)) (Pi.map (fun i => η.app (X i)))
          (piComparison_natTrans η X).symm ≫
        kernel.map _ _ (G.map (Pi.map a)) (Pi.map (fun i => G.map (a i)))
          (piComparison_map G X Y a).symm := by
  apply (cancel_mono (kernel.ι _)).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
  rw [η.naturality]

/-- The same original a and η give the equal two routes on cokernel
defects of product comparison. The native projection reduces the law
to the product of the actual component naturality equations η(Xᵢ);G(aᵢ)
= H(aᵢ);η(Yᵢ), retaining every original coefficient map. -/
lemma productComparisonCokernel_source_coefficient_interchange
    (H G : C ⥤ D) [H.Additive] [G.Additive] (η : H ⟶ G)
    (X Y : α → C) [HasProduct X] [HasProduct Y]
    [HasProduct (fun i => H.obj (X i))] [HasProduct (fun i => H.obj (Y i))]
    [HasProduct (fun i => G.obj (X i))] [HasProduct (fun i => G.obj (Y i))]
    [HasCokernel (piComparison H X)] [HasCokernel (piComparison H Y)]
    [HasCokernel (piComparison G X)] [HasCokernel (piComparison G Y)]
    (a : ∀ i, X i ⟶ Y i) :
    cokernel.map _ _ (H.map (Pi.map a)) (Pi.map (fun i => H.map (a i)))
        (piComparison_map H X Y a).symm ≫
        cokernel.map _ _ (η.app (∏ᶜ Y)) (Pi.map (fun i => η.app (Y i)))
          (piComparison_natTrans η Y).symm =
      cokernel.map _ _ (η.app (∏ᶜ X)) (Pi.map (fun i => η.app (X i)))
          (piComparison_natTrans η X).symm ≫
        cokernel.map _ _ (G.map (Pi.map a)) (Pi.map (fun i => G.map (a i)))
          (piComparison_map G X Y a).symm := by
  apply (cancel_epi (cokernel.π _)).1
  simp only [Category.assoc, cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]
  have h : Pi.map (fun i => H.map (a i)) ≫ Pi.map (fun i => η.app (Y i)) =
      Pi.map (fun i => η.app (X i)) ≫ Pi.map (fun i => G.map (a i)) := by
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, Pi.map_π, Pi.map_π_assoc]
    have hi := congrArg (fun f => Pi.π (fun j => H.obj (X j)) i ≫ f)
      (η.naturality (a i))
    simpa only [Category.assoc] using hi
  have ht := congrArg (fun f => f ≫ cokernel.π (piComparison G Y)) h
  simpa only [Category.assoc] using ht

end CategoryTheory.Limits.Pi
