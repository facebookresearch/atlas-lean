/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointKernelLocalFunctorTransport
public import MathlibExt.Algebra.Homology.WideJointKernelCoefficientMaps

/-!
# Original finite kernel comparisons retain coefficient and functor naturality

The actual family comparison commutes with independent original coefficient
squares and with any natural transformation of zero-preserving functors.
Both laws are earned against the native kernel inclusion. Identity functor
transport is the original earned product-kernel chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X X' : C} {Y Y' : I → C}
  (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => F.obj (Y' i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasKernel (Pi.lift (fun i => F.map (g i)))]

/-- Original coefficient squares commute with the actual zero-preserving family comparison. -/
theorem wideJointKernelComparison_naturality (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i) :
    F.map (wideJointKernelMap f K g L hL p q w) ≫ wideJointKernelComparison F g L =
      wideJointKernelComparison F f K ≫
        kernel.map (Pi.lift (fun i => F.map (f i))) (Pi.lift (fun i => F.map (g i)))
          (F.map p) (Pi.map (fun i => F.map (q i)))
          (familyProduct_coefficient_square _ _ _ _
            (by intro i; rw [← F.map_comp, ← F.map_comp, w i])) := by
  apply (cancel_mono (kernel.ι (Pi.lift (fun i => F.map (g i))))).mp
  simp only [Category.assoc, wideJointKernelComparison_ι, kernel.map, kernel.lift_ι,
    wideJointKernelComparison_ι_assoc]
  rw [← F.map_comp, wideJointKernelMap_ι, F.map_comp]

section Transformation

variable (G : C ⥤ D) [Functor.PreservesZeroMorphisms G]
  [HasProduct (fun i => G.obj (Y i))]
  [HasKernel (Pi.lift (fun i => G.map (f i)))]

/-- Actual natural-transformation components commute with original finite-family
kernel transport. -/
theorem wideJointKernelComparison_transformation (a : F ⟶ G) :
    a.app (wideJointKernel f K) ≫ wideJointKernelComparison G f K =
      wideJointKernelComparison F f K ≫
        kernel.map (Pi.lift (fun i => F.map (f i))) (Pi.lift (fun i => G.map (f i)))
          (a.app X) (Pi.map (fun i => a.app (Y i)))
          (familyProduct_coefficient_square _ _ _ _ (fun i => a.naturality (f i))) := by
  apply (cancel_mono (kernel.ι (Pi.lift (fun i => G.map (f i))))).mp
  simp only [Category.assoc, wideJointKernelComparison_ι, kernel.map, kernel.lift_ι,
    wideJointKernelComparison_ι_assoc]
  exact (a.naturality (wideJointKernelι f K)).symm

end Transformation

section Identity

variable [HasProduct Y] [HasKernel (Pi.lift f)]

/-- Identity-functor transport is the original earned product-kernel chart. -/
theorem wideJointKernelComparison_id (hK : ∀ i, IsLimit (K i)) :
    wideJointKernelComparison (𝟭 C) f K = (wideJointKernelProductIso f K hK).hom := by
  apply (cancel_mono (kernel.ι (Pi.lift f))).mp
  simp only [wideJointKernelComparison_ι, wideJointKernelProductIso_hom_ι, Functor.id_map]

end Identity

end CategoryTheory.Limits.JointEquations

