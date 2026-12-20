/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonFamilies
public import MathlibExt.Algebra.Homology.ShortComplex.RelativeSubmoduleQuotientSequence

/-!
# Source-filtration refinement in actual filtered-range coordinates

Refining the source filtration while keeping the original target filtration
fixed enlarges the comparison-image submodule in the same filtered range.
The native relative quotient sequence describes the resulting kernel layer.
Its factor map agrees with the actual filtered-range quotient map and hence
with the native cokernel refinement through the existing quotient charts.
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

/-- Enlarging the original source filtration enlarges its image in the same filtered range. -/
theorem filteredRangeSourceImage_le :
    (f.filteredRangeComparison F₀ G (hF.trans h₁)).range ≤
      (f.filteredRangeComparison F₁ G h₁).range := by
  rw [filteredRangeComparison_range, filteredRangeComparison_range]
  exact Submodule.comap_mono (Submodule.map_mono hF)

/-- The existing relative quotient row for the two original filtered images. -/
abbrev filteredRangeSourceRefinementRow :=
  Submodule.relativeSubmoduleRow (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁)

/-- The source-refinement quotient row is the native short exact relative quotient sequence. -/
theorem filteredRangeSourceRefinementRow_shortExact :
    (f.filteredRangeSourceRefinementRow F₀ F₁ G hF h₁).ShortExact :=
  Submodule.relativeSubmoduleRow_shortExact (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁)

/-- Source refinement induces the identity on the unchanged original filtered range. -/
theorem filteredRangeSourceRefinementMap_eq_id :
    (f.refinementSquare hF (le_refl G)).filteredRangeMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- The actual quotient refinement is the native factor map of the two comparison images. -/
theorem filteredRangeSourceRefinementQuotientMap_eq_factor :
    (f.refinementSquare hF (le_refl G)).filteredRangeQuotientMap (hF.trans h₁) h₁ =
      Submodule.factor (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁) := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  rfl

/-- The native cokernel refinement retains the original relative-quotient factor map. -/
@[reassoc]
theorem filteredRangeSourceRefinementCokernelMap_square :
    (f.refinementSquare hF (le_refl G)).filteredRangeCokernelMap (hF.trans h₁) h₁ ≫
        (f.filteredRangeCokernelQuotientIso F₁ G h₁).hom =
      (f.filteredRangeCokernelQuotientIso F₀ G (hF.trans h₁)).hom ≫
        ModuleCat.ofHom (Submodule.factor (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁)) := by
  rw [← f.filteredRangeSourceRefinementQuotientMap_eq_factor F₀ F₁ G hF h₁]
  exact f.filteredRangeCokernelQuotientIso_naturality F₀ G
    (f.refinementSquare hF (le_refl G)) (hF.trans h₁) h₁

end LinearMap
