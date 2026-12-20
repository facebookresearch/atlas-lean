/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeTargetRefinementMaps
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The target-refinement short exact sequence

At fixed source filtration, target refinement includes the original native
range cokernel into the refined one. Its actual quotient is the layer of
the two filtered ranges. The existing relative quotient row and constructed
old-range chart give this short exact sequence without a splitting premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G₀ G₁ : Submodule R N)
  (hG : G₀ ≤ G₁) (h₀ : F ≤ G₀.comap f)

/-- The target-layer projection kills the actual native old-range inclusion. -/
@[reassoc]
theorem filteredRangeTargetChartInclusion_projection :
    f.filteredRangeTargetChartInclusion F G₀ G₁ hG h₀ ≫
      f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀ = 0 := by
  simp only [filteredRangeTargetChartInclusion, filteredRangeTargetLayerProjection,
    Category.assoc, Iso.inv_hom_id_assoc]
  have hz := (f.filteredRangeTargetRefinementRow F G₀ G₁ hG h₀).zero
  rw [hz, Limits.comp_zero]

/-- The target-refinement row in the original native range cokernel coordinates. -/
def filteredRangeTargetRefinementNativeRow : ShortComplex (ModuleCat.{uM} R) :=
  ShortComplex.mk (f.filteredRangeTargetChartInclusion F G₀ G₁ hG h₀)
    (f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀)
    (f.filteredRangeTargetChartInclusion_projection F G₀ G₁ hG h₀)

/-- The native target-refinement row retains the original refinement map as its first leg. -/
theorem filteredRangeTargetRefinementNativeRow_f :
    (f.filteredRangeTargetRefinementNativeRow F G₀ G₁ hG h₀).f =
      f.filteredRangeTargetRefinementCokernelMap F G₀ G₁ hG h₀ :=
  f.filteredRangeTargetChartInclusion_eq_map F G₀ G₁ hG h₀

/-- The native target-refinement row is the existing relative quotient sequence in its charts. -/
def filteredRangeTargetRefinementNativeRowIso :
    f.filteredRangeTargetRefinementRow F G₀ G₁ hG h₀ ≅
      f.filteredRangeTargetRefinementNativeRow F G₀ G₁ hG h₀ :=
  ShortComplex.isoMk (f.filteredRangeTargetOldCokernelIso F G₀ G₁ hG h₀).symm
    (f.filteredRangeCokernelQuotientIso F G₁
      (h₀.trans (Submodule.comap_mono hG))).symm (Iso.refl _)
    (by simp only [filteredRangeTargetRefinementNativeRow,
      filteredRangeTargetChartInclusion, Category.assoc, Iso.inv_hom_id_assoc])
    (by simp only [filteredRangeTargetRefinementNativeRow,
      filteredRangeTargetLayerProjection, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id])

/-- Target refinement gives the native short exact filtered-range layer sequence. -/
theorem filteredRangeTargetRefinementNativeRow_shortExact :
    (f.filteredRangeTargetRefinementNativeRow F G₀ G₁ hG h₀).ShortExact :=
  ShortComplex.shortExact_of_iso
    (f.filteredRangeTargetRefinementNativeRowIso F G₀ G₁ hG h₀)
    (f.filteredRangeTargetRefinementRow_shortExact F G₀ G₁ hG h₀)

/-- The actual native target-refinement map is a monomorphism. -/
theorem filteredRangeTargetRefinementCokernelMap_mono :
    Mono (f.filteredRangeTargetRefinementCokernelMap F G₀ G₁ hG h₀) := by
  have hm := (f.filteredRangeTargetRefinementNativeRow_shortExact F G₀ G₁ hG h₀).mono_f
  rw [filteredRangeTargetRefinementNativeRow_f] at hm
  exact hm

/-- The original target-layer projection is an epimorphism. -/
theorem filteredRangeTargetLayerProjection_epi :
    Epi (f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀) :=
  (f.filteredRangeTargetRefinementNativeRow_shortExact F G₀ G₁ hG h₀).epi_g

/-- The native cokernel of target refinement is the actual original range layer. -/
def filteredRangeTargetLayerCokernelIso :
    cokernel (f.filteredRangeTargetRefinementNativeRow F G₀ G₁ hG h₀).f ≅
      ModuleCat.of R (f.filteredRangeTargetLayer G₀ G₁) :=
  let S := f.filteredRangeTargetRefinementNativeRow F G₀ G₁ hG h₀
  let hS := f.filteredRangeTargetRefinementNativeRow_shortExact F G₀ G₁ hG h₀
  letI : Epi S.g := hS.epi_g
  (cokernelIsCokernel S.f).coconePointUniqueUpToIso hS.exact.gIsCokernel

end LinearMap
