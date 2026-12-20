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
# The target-filtration layer inside the refined filtered range

Refining the target filtration embeds the original filtered range into the
new filtered range. Its native comap-subtype equivalence identifies the
relative quotient by the unchanged filtered image with the original range
quotient. The larger comparison image is already contained in that embedded
old range, so the existing relative quotient row supplies the target layer.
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

/-- The original filtered range as a submodule of the refined filtered range. -/
abbrev filteredRangeTargetOldRange : Submodule R (f.range ⊓ G₁) :=
  (f.range ⊓ G₀).comap (f.range ⊓ G₁).subtype

/-- The native subtype chart of the original filtered range in the refined range. -/
def filteredRangeTargetOldRangeEquiv : (f.range ⊓ G₀) ≃ₗ[R]
    f.filteredRangeTargetOldRange G₀ G₁ :=
  (Submodule.comapSubtypeEquivOfLe (inf_le_inf_left f.range hG)).symm

/-- The old-range chart retains the actual original target vector. -/
theorem filteredRangeTargetOldRangeEquiv_coe (y : f.range ⊓ G₀) :
    ((f.filteredRangeTargetOldRangeEquiv G₀ G₁ hG y : f.range ⊓ G₁) : N) = (y : N) := rfl

/-- The refined comparison image is contained in the original filtered range. -/
theorem filteredRangeTargetImage_le_oldRange :
    (f.filteredRangeComparison F G₁ (h₀.trans (Submodule.comap_mono hG))).range ≤
      f.filteredRangeTargetOldRange G₀ G₁ := by
  rw [filteredRangeComparison_range]
  exact Submodule.comap_mono (f.filteredImage_le_rangeInf F G₀ h₀)

/-- The original image and the image in the old-range chart are the same submodule. -/
theorem filteredRangeTargetOldRangeEquiv_image :
    (f.filteredRangeComparison F G₀ h₀).range.map
        (f.filteredRangeTargetOldRangeEquiv G₀ G₁ hG).toLinearMap =
      (f.filteredRangeComparison F G₁ (h₀.trans (Submodule.comap_mono hG))).range.comap
        (f.filteredRangeTargetOldRange G₀ G₁).subtype := by
  rw [filteredRangeComparison_range, filteredRangeComparison_range,
    Submodule.map_equiv_eq_comap_symm]
  apply Submodule.ext
  intro y
  rfl

/-- The native quotient chart of the original range in the refined relative quotient. -/
def filteredRangeTargetOldQuotientEquiv :
    (f.range ⊓ G₀) ⧸ (f.filteredRangeComparison F G₀ h₀).range ≃ₗ[R]
      (f.filteredRangeTargetOldRange G₀ G₁) ⧸
        (f.filteredRangeComparison F G₁ (h₀.trans (Submodule.comap_mono hG))).range.comap
          (f.filteredRangeTargetOldRange G₀ G₁).subtype :=
  Submodule.Quotient.equiv _ _ (f.filteredRangeTargetOldRangeEquiv G₀ G₁ hG)
    (f.filteredRangeTargetOldRangeEquiv_image F G₀ G₁ hG h₀)

/-- The old-range quotient chart retains the original vector representative. -/
theorem filteredRangeTargetOldQuotientEquiv_mk (y : f.range ⊓ G₀) :
    f.filteredRangeTargetOldQuotientEquiv F G₀ G₁ hG h₀
        (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (f.filteredRangeTargetOldRangeEquiv G₀ G₁ hG y) := rfl

/-- The original-to-refined range quotient is the existing native relative quotient row. -/
abbrev filteredRangeTargetRefinementRow :=
  Submodule.relativeSubmoduleRow (f.filteredRangeTargetImage_le_oldRange F G₀ G₁ hG h₀)

/-- The actual quotient layer between the two original filtered ranges. -/
abbrev filteredRangeTargetLayer :=
  (f.range ⊓ G₁) ⧸ (f.filteredRangeTargetOldRange G₀ G₁)

/-- The existing relative quotient row is short exact for target refinement. -/
theorem filteredRangeTargetRefinementRow_shortExact :
    (f.filteredRangeTargetRefinementRow F G₀ G₁ hG h₀).ShortExact :=
  Submodule.relativeSubmoduleRow_shortExact
    (f.filteredRangeTargetImage_le_oldRange F G₀ G₁ hG h₀)

/-- The original target-refinement map of the native range cokernels. -/
abbrev filteredRangeTargetRefinementCokernelMap :=
  (f.refinementSquare (le_refl F) hG).filteredRangeCokernelMap h₀
    (h₀.trans (Submodule.comap_mono hG))

end LinearMap
