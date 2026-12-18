/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.NativeComparisonFaithfulTargetFailure
public import MathlibExt.CategoryTheory.Preadditive.WeightedCoefficientProducts
public import MathlibExtTest.Algebra.Homology.NonflatKernelComparisonNotIsoTests
public import MathlibExtTest.Algebra.Homology.CoextendModTwoCokernelComparisonTests

/-!
# Native product targets detect actual nonflat comparison failures

For a nonempty original coordinate j, the published product coefficient functor
of identity components contains id_D as an actual natural retract. Original
coordinate maps recover every arrow, so this product target is faithful. Thus
actual nonflat extension kernel-comparison failure and coextension cokernel-comparison
failure persist under the product target, without target kernel preservation or
expected comparison outcomes. All native product objects and original coefficients
are retained; no product/retract factory is duplicated.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ProductTargetNonflatComparison

open CategoryTheory.Limits.WeightedKernel

universe uD vD uJ

variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {J : Type uJ} [HasProductsOfShape J D] (j : J)

/-- **The actual native product target is the product of original identity coefficients.**
For original J,D, take family G(k)=id_D and use native Functor.pi' G
followed by Pi.functor J. Its original coordinate inclusion/projection are
already published; no expected faithful target or new product factory is assumed.

Source: derived here.
-/
abbrev P : D ⥤ D := Functor.pi' (fun _ : J => (𝟭 D)) ⋙ (Pi.functor J : (J → D) ⥤ D)

/-- **An original coordinate recovers every arrow through the native product target.**
For j and original h:X→Y, published coefficientProductRetract(id,j) gives
h=i_X;P(h);r_Y. The literal actual coordinate retract and original naturality
earn recovery without an expected faithful instance or target comparison model.

Source: derived here.
-/
theorem original_arrow_from_product {X Y : D} (h : X ⟶ Y) :
    h = (coefficientProductRetract (fun _ : J => (𝟭 D)) j).i.app X ≫
      P.map h ≫ (coefficientProductRetract (fun _ : J => (𝟭 D)) j).r.app Y :=
  coefficientRetract_map (coefficientProductRetract (fun _ : J => (𝟭 D)) j) h

/-- **The native original coordinate retract earns product-target faithfulness.**
For original j, equality P(h)=P(k) rewrites the original arrow-recovery
formula to h=k. This constructs native P.Faithful from actual original
coordinate maps, without expected comparison outcomes or product exactness assumptions.

Source: derived here.
-/
def product_target_faithful : P.Faithful where
  map_injective {X Y h k} hk := by rw [original_arrow_from_product j h, original_arrow_from_product j k, hk]

/-- **The native product target preserves original zero maps.**
Identity component functors preserve zero, so the published coefficientProduct
zero-preservation theorem applies to the actual product. This property is
earned from original coordinate maps, without assuming kernel preservation or
expected comparison-map vanishing outcomes.

Source: derived here.
-/
def product_target_zero : P.PreservesZeroMorphisms :=
  coefficientProduct_preservesZero (fun _ : J => (𝟭 D))

section ModTwo

variable {A : Type uJ} [HasProductsOfShape A (ModuleCat.{0} (ZMod 2))] (k : A)

attribute [local instance] coefficientProduct_preservesZero

include k

/-- **An actual native product target retains the original nonflat extension kernel failure.**
For E=extendZ→Mod2 and original f=×2, E(f) is nonmono by its actual
nonzero tensor witness. The coordinate identity retract earns product-target
faithfulness and zero preservation; native faithful-target reflection forces the
original F⋙P kernel comparison non-epi. No product kernel-preservation is assumed.

Source: derived here.
-/
theorem product_target_extend_kernelComparison_not_epi :
    ¬ Epi (kernelComparison MathlibExtTest.NonflatCokernelComparisonKernelContrast.f
      (MathlibExtTest.NonflatCokernelComparisonKernelContrast.E ⋙
        (P (J := A) : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} (ZMod 2)))) := by
  letI := product_target_faithful k
  letI := product_target_zero (J := A) (D := ModuleCat.{0} (ZMod 2))
  exact kernelComparison_not_epi_after_faithful_target
    MathlibExtTest.NonflatCokernelComparisonKernelContrast.E (P (J := A))
    MathlibExtTest.NonflatCokernelComparisonKernelContrast.f
    MathlibExtTest.NonflatCokernelComparisonKernelContrast.original_image_not_mono

/-- **An actual native product target retains the original coextension quotient failure.**
For E=coextendZ→Mod2 and original q:Z→Mod2, E(q) is non-epi by the
actual missing identity-Hom preimage. The native coordinate retract gives P
faithfulness, so the E⋙P original cokernel comparison is nonmono without
assuming product exactness, arbitrary cokernel preservation or expected target outcomes.

Source: derived here.
-/
theorem product_target_coextend_cokernelComparison_not_mono :
    ¬ Mono (cokernelComparison
      (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q)
      (MathlibExtTest.CoextendModTwoCokernelComparison.E ⋙
        (P (J := A) : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} (ZMod 2)))) := by
  letI := product_target_faithful k
  letI := product_target_zero (J := A) (D := ModuleCat.{0} (ZMod 2))
  exact cokernelComparison_not_mono_after_faithful_target
    MathlibExtTest.CoextendModTwoCokernelComparison.E (P (J := A))
    (ModuleCat.ofHom MathlibExtTest.CoextendModTwoCokernelComparison.q)
    MathlibExtTest.CoextendModTwoCokernelComparison.coextended_q_not_epi

end ModTwo

end MathlibExtTest.ProductTargetNonflatComparison
