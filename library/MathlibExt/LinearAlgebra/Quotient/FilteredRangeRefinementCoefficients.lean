/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeSourceRefinementMaps
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeTargetRefinementExact
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeCoefficientRepresentation

/-!
# Primitive coefficients in source and target refinement

Original coefficient operators preserving both filtration endpoints give
maps of the native source-refinement short exact row. The coefficient maps
also commute with native target refinement. These are the original primitive
operators on chosen cokernels and relative layers, without a coefficient
exactness or invertibility premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uB uM

namespace LinearMap

variable {R : Type uR} [Ring R] {B : Type uB} [Ring B]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F₀ F₁ : Submodule R M) (G : Submodule R N)
  (hF : F₀ ≤ F₁) (h₁ : F₁ ≤ G.comap f)
  (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
  (hθ : ∀ b, f.comp (θM b) = (θN b).comp f)
  (hF₀ : ∀ b, F₀ ≤ F₀.comap (θM b)) (hF₁ : ∀ b, F₁ ≤ F₁.comap (θM b))
  (hG : ∀ b, G ≤ G.comap (θN b))

/-- The native source-refinement row map of an original coefficient operator. -/
def filteredRangeSourceRefinementCoefficient (b : B) :
    f.filteredRangeSourceRefinementNativeRow F₀ F₁ G hF h₁ ⟶
      f.filteredRangeSourceRefinementNativeRow F₀ F₁ G hF h₁ :=
  f.filteredRangeSourceRefinementNativeRowMap f F₀ F₁ G F₀ F₁ G hF h₁ hF h₁
    (θM b) (θN b) (hθ b) (hF₀ b) (hF₁ b) (hG b)

/-- The lower endpoint retains the original native coefficient map. -/
theorem filteredRangeSourceRefinementCoefficient_τ₂ (b : B) :
    (f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁ θM θN hθ hF₀ hF₁ hG b).τ₂ =
      f.filteredRangeCoefficientMap F₀ G θM θN hθ hF₀ hG (hF.trans h₁) b :=
  f.filteredRangeSourceRefinementNativeRowMap_τ₂ f F₀ F₁ G F₀ F₁ G hF h₁ hF h₁
    (θM b) (θN b) (hθ b) (hF₀ b) (hF₁ b) (hG b)

/-- The original relative layer map is the first leg of the coefficient row map. -/
theorem filteredRangeSourceRefinementCoefficient_τ₁ (b : B) :
    (f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁ θM θN hθ hF₀ hF₁ hG b).τ₁ =
      ModuleCat.ofHom (f.filteredRangeSourceLayerMap f F₀ F₁ G F₀ F₁ G hF h₁ hF h₁
        (θM b) (θN b) (hθ b) (hF₀ b) (hF₁ b) (hG b)) :=
  f.filteredRangeSourceRefinementNativeRowMap_τ₁ f F₀ F₁ G F₀ F₁ G hF h₁ hF h₁
    (θM b) (θN b) (hθ b) (hF₀ b) (hF₁ b) (hG b)

/-- The relative layer inclusion intertwines the original endpoint coefficient operator. -/
@[reassoc]
theorem filteredRangeSourceLayerInclusion_coefficient (b : B) :
    (f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁ θM θN hθ hF₀ hF₁ hG b).τ₁ ≫
        f.filteredRangeSourceLayerInclusion F₀ F₁ G hF h₁ =
      f.filteredRangeSourceLayerInclusion F₀ F₁ G hF h₁ ≫
        f.filteredRangeCoefficientMap F₀ G θM θN hθ hF₀ hG (hF.trans h₁) b := by
  have he := (f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁
    θM θN hθ hF₀ hF₁ hG b).comm₁₂
  rw [filteredRangeSourceRefinementCoefficient_τ₂] at he
  exact he

section Target

variable (F : Submodule R M) (G₀ G₁ : Submodule R N) (hG₀₁ : G₀ ≤ G₁)
  (h₀ : F ≤ G₀.comap f) (hFI : ∀ b, F ≤ F.comap (θM b))
  (hG₀ : ∀ b, G₀ ≤ G₀.comap (θN b)) (hG₁ : ∀ b, G₁ ≤ G₁.comap (θN b))

/-- The actual target-refinement map intertwines the original two coefficient actions. -/
@[reassoc]
theorem filteredRangeTargetRefinementCokernelMap_coefficient (b : B) :
    f.filteredRangeCoefficientMap F G₀ θM θN hθ hFI hG₀ h₀ b ≫
        f.filteredRangeTargetRefinementCokernelMap F G₀ G₁ hG₀₁ h₀ =
      f.filteredRangeTargetRefinementCokernelMap F G₀ G₁ hG₀₁ h₀ ≫
        f.filteredRangeCoefficientMap F G₁ θM θN hθ hFI hG₁
          (h₀.trans (Submodule.comap_mono hG₀₁)) b := by
  apply f.filteredRangeCokernelMap_coefficient F G₀ θM θN hθ hFI hG₀ h₀
    f F G₁ θM θN hθ hFI hG₁ (h₀.trans (Submodule.comap_mono hG₀₁))
    (f.refinementSquare (le_refl F) hG₀₁)
  · intro a
    apply LinearMap.ext
    intro x
    rfl
  · intro a
    apply LinearMap.ext
    intro x
    rfl

end Target

end LinearMap
