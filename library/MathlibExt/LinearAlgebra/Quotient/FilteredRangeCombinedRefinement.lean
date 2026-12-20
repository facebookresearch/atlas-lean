/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeSourceRefinementExact
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeTargetRefinementExact
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeCoefficientRepresentation

/-!
# Simultaneous source and target filtration refinement

An original refinement of both filtrations factors through the actual
middle range cokernel obtained by changing only the target. Its first
factor is a native monomorphism and its second factor a native epimorphism,
with the relative image and target layers already constructed. The original
point representatives and coefficient operators commute with this factorization.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uB uM

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F₀ F₁ : Submodule R M) (G₀ G₁ : Submodule R N)
  (hF : F₀ ≤ F₁) (hG : G₀ ≤ G₁)
  (h₀ : F₀ ≤ G₀.comap f) (h₁ : F₁ ≤ G₁.comap f)

/-- The original simultaneous source-and-target refinement map of native range cokernels. -/
abbrev filteredRangeCombinedRefinementMap :=
  (f.refinementSquare hF hG).filteredRangeCokernelMap h₀ h₁

/-- The actual middle native cokernel after target refinement and before source refinement. -/
abbrev filteredRangeRefinementMiddle :=
  f.filteredRangeCokernel F₀ G₁ (h₀.trans (Submodule.comap_mono hG))

/-- The original simultaneous refinement factors through its actual middle cokernel. -/
theorem filteredRangeCombinedRefinementMap_factor :
    f.filteredRangeCombinedRefinementMap F₀ F₁ G₀ G₁ hF hG h₀ h₁ =
      f.filteredRangeTargetRefinementCokernelMap F₀ G₀ G₁ hG h₀ ≫
        f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G₁ hF h₁ := by
  have hs : f.refinementSquare hF hG =
      (f.refinementSquare (le_refl F₀) hG).comp
        (f.refinementSquare hF (le_refl G₁)) := by
    apply StrictnessSquare.ext <;> rfl
  change (f.refinementSquare hF hG).filteredRangeCokernelMap h₀ h₁ = _
  rw [hs, StrictnessSquare.filteredRangeCokernelMap_comp]

/-- The target-refinement factor is a native monomorphism. -/
theorem filteredRangeCombinedRefinement_first_mono :
    Mono (f.filteredRangeTargetRefinementCokernelMap F₀ G₀ G₁ hG h₀) :=
  f.filteredRangeTargetRefinementCokernelMap_mono F₀ G₀ G₁ hG h₀

/-- The source-refinement factor is a native epimorphism. -/
theorem filteredRangeCombinedRefinement_second_epi :
    Epi (f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G₁ hF h₁) :=
  f.filteredRangeSourceRefinementCokernelMap_epi F₀ F₁ G₁ hF h₁

/-- The simultaneous refinement retains the original vector in the refined range. -/
theorem filteredRangeCombinedRefinementMap_π (y : f.range ⊓ G₀) :
    f.filteredRangeCombinedRefinementMap F₀ F₁ G₀ G₁ hF hG h₀ h₁
        (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F₀ G₀ h₀)) y) =
      cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F₁ G₁ h₁))
        ((f.refinementSquare hF hG).filteredRangeMap y) :=
  f.filteredRangeCokernelMap_apply_π F₀ G₀ h₀ (f.refinementSquare hF hG) h₁ y

variable {B : Type uB} [Ring B]
  (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
  (hθ : ∀ b, f.comp (θM b) = (θN b).comp f)
  (hF₀ : ∀ b, F₀ ≤ F₀.comap (θM b)) (hF₁ : ∀ b, F₁ ≤ F₁.comap (θM b))
  (hG₀ : ∀ b, G₀ ≤ G₀.comap (θN b)) (hG₁ : ∀ b, G₁ ≤ G₁.comap (θN b))

/-- The original simultaneous refinement intertwines its two primitive coefficient actions. -/
@[reassoc]
theorem filteredRangeCombinedRefinementMap_coefficient (b : B) :
    f.filteredRangeCoefficientMap F₀ G₀ θM θN hθ hF₀ hG₀ h₀ b ≫
        f.filteredRangeCombinedRefinementMap F₀ F₁ G₀ G₁ hF hG h₀ h₁ =
      f.filteredRangeCombinedRefinementMap F₀ F₁ G₀ G₁ hF hG h₀ h₁ ≫
        f.filteredRangeCoefficientMap F₁ G₁ θM θN hθ hF₁ hG₁ h₁ b := by
  apply f.filteredRangeCokernelMap_coefficient F₀ G₀ θM θN hθ hF₀ hG₀ h₀
    f F₁ G₁ θM θN hθ hF₁ hG₁ h₁ (f.refinementSquare hF hG)
  · intro a
    apply LinearMap.ext
    intro x
    rfl
  · intro a
    apply LinearMap.ext
    intro x
    rfl

end LinearMap
