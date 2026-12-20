/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeTargetRefinement
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonElements

/-!
# Original vector maps in target refinement

The original native cokernel is identified with the relative quotient in
the old-range chart. Relative inclusion followed by the inverse refined
cokernel chart reproduces the actual target-refinement map. The refined
cokernel projects onto the actual quotient of the two filtered ranges.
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

/-- The native original cokernel chart into the old-range relative quotient. -/
def filteredRangeTargetOldCokernelIso :
    f.filteredRangeCokernel F G₀ h₀ ≅
      ModuleCat.of R
        ((f.filteredRangeTargetOldRange G₀ G₁) ⧸
          (f.filteredRangeComparison F G₁ (h₀.trans (Submodule.comap_mono hG))).range.comap
            (f.filteredRangeTargetOldRange G₀ G₁).subtype) :=
  f.filteredRangeCokernelQuotientIso F G₀ h₀ ≪≫
    ModuleCat.isoOfLinearEquiv (f.filteredRangeTargetOldQuotientEquiv F G₀ G₁ hG h₀)

/-- The old-cokernel chart retains every original vector representative. -/
theorem filteredRangeTargetOldCokernelIso_π (y : f.range ⊓ G₀) :
    (f.filteredRangeTargetOldCokernelIso F G₀ G₁ hG h₀).hom
        (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₀ h₀)) y) =
      Submodule.Quotient.mk (f.filteredRangeTargetOldRangeEquiv G₀ G₁ hG y) := by
  change f.filteredRangeTargetOldQuotientEquiv F G₀ G₁ hG h₀
    ((f.filteredRangeCokernelQuotientIso F G₀ h₀).hom
      (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₀ h₀)) y)) = _
  rw [filteredRangeCokernelQuotientIso_apply_π, filteredRangeTargetOldQuotientEquiv_mk]

/-- Relative inclusion expressed in the actual native range-cokernel charts. -/
def filteredRangeTargetChartInclusion : f.filteredRangeCokernel F G₀ h₀ ⟶
    f.filteredRangeCokernel F G₁ (h₀.trans (Submodule.comap_mono hG)) :=
  (f.filteredRangeTargetOldCokernelIso F G₀ G₁ hG h₀).hom ≫
    ModuleCat.ofHom
      (Submodule.relativeQuotientInclusion
        (f.filteredRangeTargetImage_le_oldRange F G₀ G₁ hG h₀)) ≫
    (f.filteredRangeCokernelQuotientIso F G₁
      (h₀.trans (Submodule.comap_mono hG))).inv

/-- The relative inclusion chart is the original native target-refinement map. -/
theorem filteredRangeTargetChartInclusion_eq_map :
    f.filteredRangeTargetChartInclusion F G₀ G₁ hG h₀ =
      f.filteredRangeTargetRefinementCokernelMap F G₀ G₁ hG h₀ := by
  apply (cancel_epi (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₀ h₀)))).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change (f.filteredRangeTargetChartInclusion F G₀ G₁ hG h₀)
      (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₀ h₀)) y) =
    (f.filteredRangeTargetRefinementCokernelMap F G₀ G₁ hG h₀)
      (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₀ h₀)) y)
  rw [filteredRangeCokernelMap_apply_π]
  change (f.filteredRangeCokernelQuotientIso F G₁
      (h₀.trans (Submodule.comap_mono hG))).inv
      (Submodule.relativeQuotientInclusion
        (f.filteredRangeTargetImage_le_oldRange F G₀ G₁ hG h₀)
        ((f.filteredRangeTargetOldCokernelIso F G₀ G₁ hG h₀).hom
          (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₀ h₀)) y))) = _
  rw [filteredRangeTargetOldCokernelIso_π, Submodule.relativeQuotientInclusion_mk,
    filteredRangeCokernelQuotientIso_inv_apply_mk]
  apply congrArg (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₁
    (h₀.trans (Submodule.comap_mono hG)))))
  apply Subtype.ext
  rfl

/-- The refined native cokernel projected onto the actual target-range layer. -/
def filteredRangeTargetLayerProjection :
    f.filteredRangeCokernel F G₁ (h₀.trans (Submodule.comap_mono hG)) ⟶
      ModuleCat.of R (f.filteredRangeTargetLayer G₀ G₁) :=
  (f.filteredRangeCokernelQuotientIso F G₁
      (h₀.trans (Submodule.comap_mono hG))).hom ≫
    ModuleCat.ofHom
      (Submodule.factor (f.filteredRangeTargetImage_le_oldRange F G₀ G₁ hG h₀))

/-- The actual target-layer projection retains the original refined-range representative. -/
theorem filteredRangeTargetLayerProjection_π (y : f.range ⊓ G₁) :
    f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀
        (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₁
          (h₀.trans (Submodule.comap_mono hG)))) y) = Submodule.Quotient.mk y := by
  change Submodule.factor (f.filteredRangeTargetImage_le_oldRange F G₀ G₁ hG h₀)
    ((f.filteredRangeCokernelQuotientIso F G₁
      (h₀.trans (Submodule.comap_mono hG))).hom
      (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₁
        (h₀.trans (Submodule.comap_mono hG)))) y)) = _
  rw [filteredRangeCokernelQuotientIso_apply_π]
  rfl

end LinearMap
