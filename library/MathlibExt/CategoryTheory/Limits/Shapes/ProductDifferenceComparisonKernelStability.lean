/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ProductDifferenceComparisonPostcomposition
public import MathlibExt.CategoryTheory.Limits.Shapes.SquareZeroSequentialProductDifference

/-!
# The actual difference preserves the product-comparison kernel

The source map H(δ) and target map δ_H form the native product-comparison
square. Consequently the original H(δ) acts on ker(π_H). This is the
actual product-preservation defect and not an assumed exactness outcome.
The dual quotient coker(π_H) inherits the original target δ_H action.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Limits.Pi

open CategoryTheory CategoryTheory.Limits

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] {α : Type w}

/-- For an actual sequential family X and adjacent-zero bonds b, every
additive H sends the primitive zero composites to zero. The difference
on the actual product of H(X) is therefore invertible by the published
square-zero product theorem, without preservation of the product of X. -/
lemma mappedFamilyDifference_squareZero_isIso
    (H : C ⥤ D) [H.Additive] (X : ℕ → C)
    [HasProduct (fun n => H.obj (X n))]
    (b : ∀ n, X (n + 1) ⟶ X n) (hb : ∀ n, b (n + 1) ≫ b n = 0) :
    IsIso (reindexedDifference (fun n => H.obj (X n)) Nat.succ
      (fun n => H.map (b n))) := by
  apply squareZeroSequentialProductDifference_isIso_of_projection
    (fun n => H.obj (X n)) (fun n => H.map (b n))
  · intro n
    rw [← H.map_comp, hb n, H.map_zero]
  · intro n
    exact reindexedDifference_π (fun n => H.obj (X n)) Nat.succ (fun n => H.map (b n)) n

/-- For original X,r,b and additive H, put π_H : H(∏X) → ∏H(X).
The native kernel.map of its commuting difference square is an actual
endomorphism of ker π_H. This uses the original Hδ and δ_H as endpoints,
with no product preservation or kernel-stability premise. -/
def productComparisonKernelDifference (H : C ⥤ D) [H.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a)
    [HasKernel (piComparison H X)] :
    kernel (piComparison H X) ⟶ kernel (piComparison H X) :=
  kernel.map _ _ (H.map (reindexedDifference X r b))
    (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)))
    (piComparison_reindexedDifference H X r b).symm

/-- The product-comparison kernel difference followed by its actual
inclusion equals the inclusion followed by H(δ). This reads the
original stability law and makes the defect endomorphism unique. -/
@[reassoc]
lemma productComparisonKernelDifference_ι (H : C ⥤ D) [H.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a)
    [HasKernel (piComparison H X)] :
    productComparisonKernelDifference H X r b ≫ kernel.ι (piComparison H X) =
      kernel.ι (piComparison H X) ≫ H.map (reindexedDifference X r b) := by
  simp only [productComparisonKernelDifference, kernel.map, kernel.lift_ι]

/-- The same original product-comparison square induces the target
difference on coker π_H through native cokernel.map. This is the
quotient defect of product preservation, using δ_H on the original
product of mapped factors and Hδ on the original source. -/
def productComparisonCokernelDifference (H : C ⥤ D) [H.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a)
    [HasCokernel (piComparison H X)] :
    cokernel (piComparison H X) ⟶ cokernel (piComparison H X) :=
  cokernel.map _ _ (H.map (reindexedDifference X r b))
    (reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)))
    (piComparison_reindexedDifference H X r b).symm

/-- The original quotient projection followed by the product-comparison
cokernel difference equals δ_H followed by that projection. This fixes
the exact endpoint and sign on the actual quotient defect. -/
@[reassoc]
lemma π_productComparisonCokernelDifference (H : C ⥤ D) [H.Additive]
    (X : α → C) [HasProduct X] [HasProduct (fun a => H.obj (X a))]
    (r : α → α) (b : ∀ a, X (r a) ⟶ X a)
    [HasCokernel (piComparison H X)] :
    cokernel.π (piComparison H X) ≫ productComparisonCokernelDifference H X r b =
      reindexedDifference (fun a => H.obj (X a)) r (fun a => H.map (b a)) ≫
        cokernel.π (piComparison H X) := by
  simp only [productComparisonCokernelDifference, cokernel.map, cokernel.π_desc]

/-- If the original sequential bonds satisfy bₙ₊₁ ≫ bₙ = 0, their
mapped product shift has square zero. The same native product-comparison
kernel is stable under the inverse id plus shift, so the original defect
difference is invertible without product preservation. -/
lemma productComparisonKernelDifference_squareZero_isIso
    (H : C ⥤ D) [H.Additive] (X : ℕ → C)
    [HasProduct X] [HasProduct (fun n => H.obj (X n))]
    (b : ∀ n, X (n + 1) ⟶ X n) (hb : ∀ n, b (n + 1) ≫ b n = 0)
    [HasKernel (piComparison H X)] :
    IsIso (productComparisonKernelDifference H X Nat.succ b) := by
  letI := mappedFamilyDifference_squareZero_isIso (𝟭 C) X b hb
  letI := mappedFamilyDifference_squareZero_isIso H X b hb
  unfold productComparisonKernelDifference
  infer_instance

/-- The same adjacent-zero original bonds make the actual quotient
defect difference invertible. Native cokernel.map sees two isomorphic
endpoints of the original product-comparison square; no global product
preservation, flatness or vanishing of the defect is required. -/
lemma productComparisonCokernelDifference_squareZero_isIso
    (H : C ⥤ D) [H.Additive] (X : ℕ → C)
    [HasProduct X] [HasProduct (fun n => H.obj (X n))]
    (b : ∀ n, X (n + 1) ⟶ X n) (hb : ∀ n, b (n + 1) ≫ b n = 0)
    [HasCokernel (piComparison H X)] :
    IsIso (productComparisonCokernelDifference H X Nat.succ b) := by
  letI := mappedFamilyDifference_squareZero_isIso (𝟭 C) X b hb
  letI := mappedFamilyDifference_squareZero_isIso H X b hb
  unfold productComparisonCokernelDifference
  infer_instance

end CategoryTheory.Limits.Pi
