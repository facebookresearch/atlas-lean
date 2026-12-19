/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ComparisonDefectCoefficientComposition
public import MathlibExt.CategoryTheory.Limits.ProductKernelComparisonDefectNaturality
public import MathlibExt.CategoryTheory.Limits.ProductCokernelComparisonDefectNaturality

/-!
# Actual source and coefficient maps commute on native comparison defects

For an original arrow square f;q=p;g and an actual coefficient transformation
τ:F→G, the source and coefficient defect maps have the same original map
value after comparison-kernel inclusion or before comparison-cokernel projection.
Original τ naturality on the native source kernel/cokernel maps proves interchange,
retaining actual source/coeff directions without expected defect models or maps
supplied as outcomes. Product target specialization uses the existing source defect maps.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uA vA uC vC uD vD

variable {A : Type uA} [Category.{vA} A] [HasZeroMorphisms A]
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasZeroMorphisms (C × D)]
  (F G : A ⥤ C × D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (τ : F ⟶ G) {X Y X' Y' : A} (f : X ⟶ Y) (g : X' ⟶ Y')
  (p : X ⟶ X') (q : Y ⟶ Y') (hpq : f ≫ q = p ≫ g)

/-- **Actual source and coefficient comparison-kernel defect routes commute.**
For original f,g,p,q and τ, source map then coefficient at g and
coefficient at f then target source map have the same inclusion characteristic.
Original τ naturality on kernel.map(f,g,p,q) proves equality after native
kernel inclusion cancellation, with no expected comparison-defect outcome premise.

Source: derived here.
-/
theorem kernelComparisonDefect_source_coefficient_interchange
    [HasKernel f] [HasKernel g]
    [HasKernel (F.map f)] [HasKernel (F.map g)] [HasKernel (G.map f)] [HasKernel (G.map g)]
    [HasKernel (F.map f).1] [HasKernel (F.map f).2] [HasKernel (F.map g).1] [HasKernel (F.map g).2]
    [HasKernel (G.map f).1] [HasKernel (G.map f).2] [HasKernel (G.map g).1] [HasKernel (G.map g).2]
    [HasKernel (kernelComparison f F)] [HasKernel (kernelComparison g F)]
    [HasKernel (kernelComparison f G)] [HasKernel (kernelComparison g G)] :
    kernelComparisonDefectMap F f g p q hpq ≫ kernelComparisonDefectCoefficientMap F G τ g =
      kernelComparisonDefectCoefficientMap F G τ f ≫ kernelComparisonDefectMap G f g p q hpq := by
  apply (cancel_mono (kernel.ι (kernelComparison g G))).mp
  simp only [Category.assoc, kernelComparisonDefectCoefficientMap_ι,
    kernelComparisonDefectCoefficientMap_ι_assoc]
  rw [← Category.assoc, kernelComparisonDefectMap_ι, Category.assoc,
    kernelComparisonDefectMap_ι]
  have hn := congrArg (fun h => kernel.ι (kernelComparison f F) ≫ h)
    (τ.naturality (kernel.map f g p q hpq))
  simpa only [Category.assoc] using hn

/-- **Actual source and coefficient comparison-cokernel defect routes commute.**
For the same original source square and τ, native projection of source then
coefficient equals coefficient then source by τ naturality on original cokernel.map.
Epimorphic native comparison-defect projection proves equality, retaining actual
coefficient direction without expected defect maps, kernels or quotient model premises.

Source: derived here.
-/
theorem cokernelComparisonDefect_source_coefficient_interchange
    [HasCokernel f] [HasCokernel g]
    [HasCokernel (F.map f)] [HasCokernel (F.map g)] [HasCokernel (G.map f)] [HasCokernel (G.map g)]
    [HasCokernel (F.map f).1] [HasCokernel (F.map f).2]
    [HasCokernel (F.map g).1] [HasCokernel (F.map g).2]
    [HasCokernel (G.map f).1] [HasCokernel (G.map f).2]
    [HasCokernel (G.map g).1] [HasCokernel (G.map g).2]
    [HasCokernel (cokernelComparison f F)] [HasCokernel (cokernelComparison g F)]
    [HasCokernel (cokernelComparison f G)] [HasCokernel (cokernelComparison g G)] :
    cokernelComparisonDefectMap F f g p q hpq ≫
        cokernelComparisonDefectCoefficientMap F G τ g =
      cokernelComparisonDefectCoefficientMap F G τ f ≫ cokernelComparisonDefectMap G f g p q hpq := by
  apply (cancel_epi (cokernel.π (cokernelComparison f F))).mp
  rw [← Category.assoc, cokernelComparisonDefectMap_π, Category.assoc,
    cokernelComparisonDefectCoefficientMap_π,
    cokernelComparisonDefectCoefficientMap_π_assoc]
  have hn := congrArg (fun h => h ≫ cokernel.π (cokernelComparison g G))
    (τ.naturality (cokernel.map f g p q hpq))
  simpa only [Category.assoc] using hn

end CategoryTheory.Limits
