/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeSourceRefinement

/-!
# The actual kernel of source-filtration refinement

The existing native cokernel charts transport the source-refinement map
to the factor map between its two image quotients. Native kernel transport
and the existing relative quotient equivalence identify its chosen kernel
with the relative layer of the two filtered images. These constructions
keep the original target filtration and add no splitting hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F₀ F₁ : Submodule R M) (G : Submodule R N)
  (hF : F₀ ≤ F₁) (h₁ : F₁ ≤ G.comap f)

/-- The actual source-refinement map of the two native filtered-range cokernels. -/
abbrev filteredRangeSourceRefinementCokernelMap :=
  (f.refinementSquare hF (le_refl G)).filteredRangeCokernelMap (hF.trans h₁) h₁

/-- The relative layer of the two original image submodules inside the same filtered range. -/
abbrev filteredRangeSourceImageLayer :=
  (f.filteredRangeComparison F₁ G h₁).range ⧸
    (f.filteredRangeComparison F₀ G (hF.trans h₁)).range.comap
      (f.filteredRangeComparison F₁ G h₁).range.subtype

/-- Native kernel transport changes source refinement to the original quotient factor map. -/
def filteredRangeSourceRefinementKernelTransportIso :
    kernel (f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G hF h₁) ≅
      kernel (ModuleCat.ofHom
        (Submodule.factor (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁))) :=
  kernel.mapIso (f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G hF h₁)
    (ModuleCat.ofHom (Submodule.factor (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁)))
    (f.filteredRangeCokernelQuotientIso F₀ G (hF.trans h₁))
    (f.filteredRangeCokernelQuotientIso F₁ G h₁)
    (f.filteredRangeSourceRefinementCokernelMap_square F₀ F₁ G hF h₁)

/-- The chosen source-refinement kernel is the existing relative quotient of its two images. -/
def filteredRangeSourceRefinementKernelIso :
    kernel (f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G hF h₁) ≅
      ModuleCat.of R (f.filteredRangeSourceImageLayer F₀ F₁ G hF h₁) :=
  f.filteredRangeSourceRefinementKernelTransportIso F₀ F₁ G hF h₁ ≪≫
    ModuleCat.kernelIsoKer
      (ModuleCat.ofHom (Submodule.factor (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁))) ≪≫
    (ModuleCat.isoOfLinearEquiv
      (Submodule.relativeQuotientKernelEquiv
        (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁))).symm

end LinearMap
