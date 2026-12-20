/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeRefinementCoefficients

/-!
# Original coefficient operators on the target-range layer

The primitive target operator preserves the old filtered range inside the
refined range. Its native quotient map therefore acts on the actual target
layer, retaining every original vector representative. The layer projection
intertwines this map with the original native cokernel coefficient map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uB uM

namespace LinearMap

variable {R : Type uR} [Ring R] {B : Type uB} [Ring B]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G₀ G₁ : Submodule R N)
  (hG : G₀ ≤ G₁) (h₀ : F ≤ G₀.comap f)
  (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
  (hθ : ∀ b, f.comp (θM b) = (θN b).comp f)
  (hF : ∀ b, F ≤ F.comap (θM b))
  (hG₀ : ∀ b, G₀ ≤ G₀.comap (θN b)) (hG₁ : ∀ b, G₁ ≤ G₁.comap (θN b))

/-- The original coefficient operator preserves the old range inside the refined range. -/
theorem filteredRangeTargetOldRange_coefficient (b : B) :
    f.filteredRangeTargetOldRange G₀ G₁ ≤
      (f.filteredRangeTargetOldRange G₀ G₁).comap
        (f.coefficientStrictnessSquare F G₁ θM θN hθ hF hG₁ b).filteredRangeMap := by
  intro y hy
  change (θN b) (y : N) ∈ f.range ⊓ G₀
  exact ⟨((f.coefficientStrictnessSquare F G₁ θM θN hθ hF hG₁ b).
    filteredRangeMap y).property.1, hG₀ b hy.2⟩

/-- The native target-layer quotient map of the original coefficient operator. -/
def filteredRangeTargetLayerCoefficientMap (b : B) :
    f.filteredRangeTargetLayer G₀ G₁ →ₗ[R] f.filteredRangeTargetLayer G₀ G₁ :=
  (f.filteredRangeTargetOldRange G₀ G₁).mapQ
    (f.filteredRangeTargetOldRange G₀ G₁)
    (f.coefficientStrictnessSquare F G₁ θM θN hθ hF hG₁ b).filteredRangeMap
    (f.filteredRangeTargetOldRange_coefficient F G₀ G₁ θM θN hθ hF hG₀ hG₁ b)

/-- The target-layer coefficient map retains the original target-side vector action. -/
theorem filteredRangeTargetLayerCoefficientMap_mk (b : B) (y : f.range ⊓ G₁) :
    f.filteredRangeTargetLayerCoefficientMap F G₀ G₁ θM θN hθ hF hG₀ hG₁ b
        (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        ((f.coefficientStrictnessSquare F G₁ θM θN hθ hF hG₁ b).filteredRangeMap y) := rfl

/-- The native target-layer projection intertwines the two original coefficient maps. -/
@[reassoc]
theorem filteredRangeTargetLayerProjection_coefficient (b : B) :
    f.filteredRangeCoefficientMap F G₁ θM θN hθ hF hG₁
        (h₀.trans (Submodule.comap_mono hG)) b ≫
        f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀ =
      f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀ ≫
        ModuleCat.ofHom
          (f.filteredRangeTargetLayerCoefficientMap F G₀ G₁ θM θN hθ hF hG₀ hG₁ b) := by
  apply (cancel_epi (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₁
    (h₀.trans (Submodule.comap_mono hG)))))).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀
      (f.filteredRangeCoefficientMap F G₁ θM θN hθ hF hG₁
        (h₀.trans (Submodule.comap_mono hG)) b
        (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₁
          (h₀.trans (Submodule.comap_mono hG)))) y)) =
    f.filteredRangeTargetLayerCoefficientMap F G₀ G₁ θM θN hθ hF hG₀ hG₁ b
      (f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀
        (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G₁
          (h₀.trans (Submodule.comap_mono hG)))) y))
  rw [filteredRangeCoefficientRepresentation_apply_π,
    filteredRangeTargetLayerProjection_π, filteredRangeTargetLayerProjection_π,
    filteredRangeTargetLayerCoefficientMap_mk]

/-- The layer coefficient operator commutes with the actual target-refinement inclusion. -/
@[reassoc]
theorem filteredRangeTargetRefinementLayer_coefficient (b : B) :
    f.filteredRangeTargetRefinementCokernelMap F G₀ G₁ hG h₀ ≫
        f.filteredRangeCoefficientMap F G₁ θM θN hθ hF hG₁
          (h₀.trans (Submodule.comap_mono hG)) b ≫
        f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀ = 0 := by
  rw [Category.assoc, filteredRangeTargetLayerProjection_coefficient,
    ← Category.assoc, ← filteredRangeTargetChartInclusion_eq_map,
    filteredRangeTargetChartInclusion_projection, Limits.zero_comp]

end LinearMap
