/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedCoefficientProducts

/-!
# Preservation of one original kernel by native product coefficients

For zero-preserving coefficient functors $F_i:C\to D$ and the indicated products in $D$,
the native product coefficient functor preserves the kernel of an original arrow exactly
when every component does. A killed product arrow lifts through each mapped original kernel
cone and the native product lift joins those actual lifts. The reverse implication uses the
canonical coordinate retracts. No target kernel or expected product-kernel isomorphism is
assumed. This includes empty and finite coefficient families.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
variable {I : Type uI} [HasProductsOfShape I D] (F : I → (C ⥤ D))
variable [∀ i, (F i).PreservesZeroMorphisms]
variable {X Y : C} (f : X ⟶ Y) [HasKernel f]

local instance productCoefficientZero :
    (Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D)).PreservesZeroMorphisms :=
  coefficientProduct_preservesZero F

/-- **The original mapped product-kernel fork is limit componentwise.**
For zero-preserving $F_i:C\to D$ preserving the kernel of one actual $f:X\to Y$, and
products in $D$, the fork with point $\prod_iF_i(\ker f)$ and original product of
mapped inclusions is limit. Native component lifts and the product lift earn both factorization
and uniqueness; no target-kernel or outcome-isomorphism premise is used.

Source: derived here.
-/
def mappedOriginalKernelFork_coefficientProduct
    [∀ i, PreservesLimit (parallelPair f 0) (F i)] :
    IsLimit (KernelFork.ofι
      ((Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D)).map (kernel.ι f))
      (by rw [← Functor.map_comp, kernel.condition, Functor.map_zero])) := by
  let liftComponent : ∀ {Z : D}
      (h : Z ⟶ ∏ᶜ fun i => (F i).obj X)
      (_ : h ≫ Pi.map (fun i => (F i).map f) = 0) (i : I),
      { u : Z ⟶ (F i).obj (kernel f) //
          u ≫ (F i).map (kernel.ι f) = h ≫ Pi.π (fun j => (F j).obj X) i } :=
    fun {Z} h hh i => KernelFork.IsLimit.lift'
      (isLimitOfHasKernelOfPreservesLimit (F i) f)
      (h ≫ Pi.π (fun j => (F j).obj X) i) (by
        have hw := congrArg (fun m => m ≫ Pi.π (fun j => (F j).obj Y) i) hh
        simpa only [Category.assoc, Pi.map_π, zero_comp] using hw)
  refine KernelFork.IsLimit.ofι
    ((Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D)).map (kernel.ι f))
    (by rw [← Functor.map_comp, kernel.condition, Functor.map_zero])
    (fun {Z} h hh => Pi.lift (fun i => (liftComponent h hh i).1)) ?_ ?_
  · intro Z h hh
    apply Pi.hom_ext
    intro i
    change (Pi.lift (fun j => (liftComponent h hh j).1) ≫
        Pi.map (fun j => (F j).map (kernel.ι f))) ≫
        Pi.π (fun j => (F j).obj X) i = h ≫ Pi.π (fun j => (F j).obj X) i
    simp only [Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc]
    exact (liftComponent h hh i).2
  · intro Z h hh m hm
    apply Pi.hom_ext
    intro i
    rw [Pi.lift_comp_π]
    apply Fork.IsLimit.hom_ext (isLimitOfHasKernelOfPreservesLimit (F i) f)
    change (m ≫ Pi.π (fun j => (F j).obj (kernel f)) i) ≫
        (F i).map (kernel.ι f) = (liftComponent h hh i).1 ≫ (F i).map (kernel.ι f)
    rw [(liftComponent h hh i).2]
    have hw := congrArg (fun a => a ≫ Pi.π (fun j => (F j).obj X) i) hm
    change (m ≫ Pi.map (fun j => (F j).map (kernel.ι f))) ≫
      Pi.π (fun j => (F j).obj X) i = h ≫ Pi.π (fun j => (F j).obj X) i at hw
    simpa only [Category.assoc, Pi.map_π] using hw

/-- **Preservation of the original kernel assembles through the native product coefficients.**
For zero-preserving $F_i:C\to D$, products in $D$, and an original kernel of $f$,
componentwise preservation implies preservation by the canonical product coefficient functor.
The proof uses its actual mapped original kernel fork, not a chosen replacement complex.

Source: derived here.
-/
theorem preservesKernel_coefficientProduct
    [∀ i, PreservesLimit (parallelPair f 0) (F i)] :
    PreservesLimit (parallelPair f 0)
      (Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D)) := by
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
  exact (KernelFork.isLimitMapConeEquiv
    (KernelFork.ofι (kernel.ι f) (kernel.condition f))
    (Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D))).symm
      (mappedOriginalKernelFork_coefficientProduct F f)

/-- **Native product coefficients preserve the actual kernel exactly componentwise.**
For zero-preserving $F_i:C\to D$ with the indicated products and an original arrow $f$
having a kernel, the product preserves that kernel if and only if every component does.
Assembly uses the actual product of mapped original cones; reflection uses the original
coordinate inclusions and projections. No unrelated kernel preservation is assumed.

Source: derived here.
-/
theorem preservesKernel_coefficientProduct_iff :
    PreservesLimit (parallelPair f 0)
        (Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D)) ↔
      ∀ i, PreservesLimit (parallelPair f 0) (F i) := by
  constructor
  · intro h
    letI : PreservesLimit (parallelPair f 0)
        (Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D)) := h
    intro i
    exact preservesKernel_coefficientRetract (coefficientProductRetract F i) f
  · intro h
    letI : ∀ i, PreservesLimit (parallelPair f 0) (F i) := h
    exact preservesKernel_coefficientProduct F f

end CategoryTheory.Limits.WeightedKernel
