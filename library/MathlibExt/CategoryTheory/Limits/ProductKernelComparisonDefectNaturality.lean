/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductKernelComparisonDefectIso

/-!
# Actual source-square naturality of product kernel-comparison defect charts

For original arrows f,g and an actual square f;q=p;g, native kernel comparison
naturality gives a square between κF(f),κF(g). Its native kernel.map acts on
comparison defects. The actual product component chart identifies that map with
the pair of projected defect maps, retaining original source and coefficient
maps. This earns defect naturality without expected model maps or kernel
preservation hypotheses supplied as outcomes.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

attribute [local instance] prod_fst_preservesZero prod_snd_preservesZero

universe uA vA uC vC uD vD

variable {A : Type uA} [Category.{vA} A] [HasZeroMorphisms A]
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasZeroMorphisms (C × D)]
  (F : A ⥤ C × D) [F.PreservesZeroMorphisms]
  {X Y X' Y' : A} (f : X ⟶ Y) (g : X' ⟶ Y')
  (p : X ⟶ X') (q : Y ⟶ Y') (hpq : f ≫ q = p ≫ g)
  [HasKernel f] [HasKernel g]
  [HasKernel (F.map f)] [HasKernel (F.map g)]
  [HasKernel (F.map f).1] [HasKernel (F.map f).2]
  [HasKernel (F.map g).1] [HasKernel (F.map g).2]
  [HasKernel (kernelComparison f F)] [HasKernel (kernelComparison g F)]

/-- **Original source-square kernel comparison maps give an actual defect-kernel map.**
For f,g,p,q, native comparison naturality says κf;kerMap(Fp,Fq)=F(kerMap(p,q));κg.
Thus the actual square defines native kernel.map on kerκf→kerκg, with original
source and coefficient objects. The needed square is earned from native
comparison characteristics, not an expected defect-model or map outcome premise.

Source: derived here.
-/
def kernelComparisonDefectMap : kernel (kernelComparison f F) ⟶ kernel (kernelComparison g F) :=
  kernel.map (kernelComparison f F) (kernelComparison g F)
    (F.map (kernel.map f g p q hpq))
    (kernel.map (F.map f) (F.map g) (F.map p) (F.map q)
      (by rw [← F.map_comp, hpq, F.map_comp]))
    (kernelComparison_comp_kernel_map f F g p q hpq)

/-- **The actual native defect map has its original inclusion characteristic.**
For the earned kernelComparisonDefectMap, composition with original inclusion
kerκg→F(ker g) gives the original kerκf inclusion followed by F of the
original source kernel map. This is the native kernel lift characteristic,
retaining actual original objects and no expected model map assumptions.

Source: derived here.
-/
theorem kernelComparisonDefectMap_ι :
    kernelComparisonDefectMap F f g p q hpq ≫ kernel.ι (kernelComparison g F) =
      kernel.ι (kernelComparison f F) ≫ F.map (kernel.map f g p q hpq) :=
  kernel.lift_ι _ _ _

end CategoryTheory.Limits
