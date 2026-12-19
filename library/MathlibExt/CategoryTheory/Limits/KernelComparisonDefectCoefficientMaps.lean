/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductKernelComparisonDefectNaturality
public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFunctorCoherence

/-!
# Actual coefficient transformations on native kernel-comparison defect kernels

For zero-preserving F,G:C→D and an actual natural transformation τ, native
kernelComparison naturality gives a square between κF and κG. Its source
map is τ at original ker(f), and target map is the native kernel map of
τ(X),τ(Y). Native kernel.map on that actual square gives a map of
comparison-defect kernels, retaining original objects and requiring no comparison
isomorphism, exactness or defect-model outcome premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

open WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (τ : F ⟶ G) {X Y : C} (f : X ⟶ Y) [HasKernel f]
  [HasKernel (F.map f)] [HasKernel (G.map f)]
  [HasKernel (kernelComparison f F)] [HasKernel (kernelComparison f G)]

/-- **Actual coefficient naturality gives a native map of kernel-comparison defect kernels.**
For τ and original f, the actual κ square has source τ(ker f) and
native target kernel.map(τX,τY). Its native kernel.map therefore acts from
kerκF to kerκG, with original coefficient direction and no assumed comparison
Iso or expected defect model supplied as data.

Source: derived here.
-/
def kernelComparisonDefectCoefficientMap :
    kernel (kernelComparison f F) ⟶ kernel (kernelComparison f G) :=
  kernel.map (kernelComparison f F) (kernelComparison f G)
    (τ.app (kernel f))
    (kernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f))
    (kernelComparison_natTrans f F G τ)

/-- **The actual defect coefficient map has its original inclusion characteristic.**
For the native map just constructed, compose with original kerκG inclusion.
The result is kerκF inclusion followed by τ(ker f). This is native
kernel lift factorization on actual comparison objects, not an expected coefficient
model or defect naturality outcome hypothesis.

Source: derived here.
-/
@[reassoc] theorem kernelComparisonDefectCoefficientMap_ι :
    kernelComparisonDefectCoefficientMap F G τ f ≫ kernel.ι (kernelComparison f G) =
      kernel.ι (kernelComparison f F) ≫ τ.app (kernel f) :=
  kernel.lift_ι _ _ _

/-- **The actual identity coefficient transformation gives the identity comparison-defect map.**
For original F and f, native τ=id components and kernel.map identities
make the actual comparison square identities. Its defect kernel map is
identity by native kernel inclusion cancellation, without an expected defect
model or assumed coefficient-kernel isomorphism outcome.

Source: derived here.
-/
theorem kernelComparisonDefectCoefficientMap_id :
    kernelComparisonDefectCoefficientMap F F (𝟙 F) f = 𝟙 (kernel (kernelComparison f F)) := by
  apply (cancel_mono (kernel.ι (kernelComparison f F))).mp
  simp only [kernelComparisonDefectCoefficientMap_ι, NatTrans.id_app,
    Category.comp_id, Category.id_comp]

end CategoryTheory.Limits
