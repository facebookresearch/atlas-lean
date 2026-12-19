/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ProductDifferenceComparisonPostcomposition
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Particular preservation and actual product-difference defects

Product preservation gives an isomorphism of the two actual difference
arrows. The native kernel and cokernel maps of that square are therefore
isomorphisms. Preservation of the original difference kernel or cokernel
then gives the corresponding coefficient-completion comparison. These
are separate hypotheses; no global exactness or flatness is asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Limits.Pi

open CategoryTheory CategoryTheory.Limits

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] {α : Type w}

/-- Let δ be the actual difference of X,r,b, and let additive H preserve
the particular product of X. The native kernel map of the product
comparison square is an isomorphism because its two endpoint maps are
the actual product comparison isomorphism. Only the stated kernels exist. -/
lemma productDifferenceKernelMap_isIso (H : C ⥤ D) [H.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [PreservesLimit (Discrete.functor X) H]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a)
    [HasKernel (H.map (reindexedDifference X r b))]
    [HasKernel (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)))] :
    IsIso (kernel.map _ _ (piComparison H X) (piComparison H X)
      (piComparison_reindexedDifference H X r b)) := by
  infer_instance

/-- For the same original δ and particular product preservation, the
native cokernel map of the product square is an isomorphism. This uses
only the actual isomorphic endpoint maps and the displayed cokernels. -/
lemma productDifferenceCokernelMap_isIso (H : C ⥤ D) [H.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [PreservesLimit (Discrete.functor X) H]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a)
    [HasCokernel (H.map (reindexedDifference X r b))]
    [HasCokernel (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)))] :
    IsIso (cokernel.map _ _ (piComparison H X) (piComparison H X)
      (piComparison_reindexedDifference H X r b)) := by
  infer_instance

/-- Let H preserve the particular product and the particular kernel
of the original difference δ. Then H(ker δ) → ker(δ_H), formed by the
native kernel comparison followed by the actual product-square kernel
map, is an isomorphism. These local preservation data are sufficient. -/
lemma productDifferenceKernelCompletionComparison_isIso
    (H : C ⥤ D) [H.Additive] (X : α → C)
    [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    [PreservesLimit (Discrete.functor X) H]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a)
    [HasKernel (reindexedDifference X r b)]
    [PreservesLimit (parallelPair (reindexedDifference X r b) 0) H]
    [HasKernel (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)))] :
    IsIso (kernelComparison (reindexedDifference X r b) H ≫
      kernel.map _ _ (piComparison H X) (piComparison H X)
        (piComparison_reindexedDifference H X r b)) := by
  letI := productDifferenceKernelMap_isIso H X r b
  infer_instance


end CategoryTheory.Limits.Pi
