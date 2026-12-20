/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeComponentCharts
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeRefinementCoefficients
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeSourceRefinementExact

/-!
# Coefficient defects of filtered-range source refinement

The native source-refinement short exact row carries the actual endomorphism
induced by a primitive coefficient operator on the original source and target
modules. Its kernel and cokernel rows form a native six-term Snake sequence.
The connecting map is also expressed in kernels and cokernels of the actual
component operators. The existing refinement row and maps are reused unchanged.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace LinearMap

universe uR uM uB

variable {R : Type uR} [Ring R] {B : Type uB} [Ring B]
variable {M N : Type uM} [AddCommGroup M] [AddCommGroup N]
variable [Module R M] [Module R N]
variable (f : M →ₗ[R] N) (F₀ F₁ : Submodule R M) (G : Submodule R N)
variable (hF : F₀ ≤ F₁) (h₁ : F₁ ≤ G.comap f)
variable (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
variable (hθ : ∀ b, f.comp (θM b) = (θN b).comp f)
variable (hF₀ : ∀ b, F₀ ≤ F₀.comap (θM b)) (hF₁ : ∀ b, F₁ ≤ F₁.comap (θM b))
variable (hG : ∀ b, G ≤ G.comap (θN b))

/-- A primitive coefficient operator on the original modules gives a canonical
Snake input on the existing short exact source-refinement row. -/
def filteredRangeCoefficientDefectInput (b : B) :
    CategoryTheory.ShortComplex.SnakeInput (ModuleCat.{uM} R) := by
  let hrow := f.filteredRangeSourceRefinementNativeRow_shortExact F₀ F₁ G hF h₁
  letI := hrow.epi_g
  letI := hrow.mono_f
  exact CategoryTheory.ShortComplex.morphismSnakeInput
    (f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁ θM θN hθ hF₀ hF₁ hG b)
    hrow.exact hrow.exact

/-- The coefficient defect sequence uses the native six-term Snake sequence. -/
abbrev filteredRangeCoefficientDefectSequence (b : B) :
    ComposableArrows (ModuleCat.{uM} R) 5 :=
  (f.filteredRangeCoefficientDefectInput F₀ F₁ G hF h₁ θM θN hθ hF₀ hF₁ hG b).
    composableArrows

/-- The actual coefficient defect sequence is exact. -/
theorem filteredRangeCoefficientDefectSequence_exact (b : B) :
    (f.filteredRangeCoefficientDefectSequence F₀ F₁ G hF h₁
      θM θN hθ hF₀ hF₁ hG b).Exact :=
  (f.filteredRangeCoefficientDefectInput F₀ F₁ G hF h₁ θM θN hθ hF₀ hF₁ hG b).
    snake_lemma

/-- The third kernel defect connects to the first cokernel defect in the native row. -/
abbrev filteredRangeCoefficientDefectδ (b : B) :
    (kernel (f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁
      θM θN hθ hF₀ hF₁ hG b)).X₃ ⟶
      (cokernel (f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁
        θM θN hθ hF₀ hF₁ hG b)).X₁ :=
  (f.filteredRangeCoefficientDefectInput F₀ F₁ G hF h₁ θM θN hθ hF₀ hF₁ hG b).δ

/-- The same connecting map in the kernels and cokernels of the actual component maps. -/
def filteredRangeCoefficientDefectCanonicalδ (b : B) :
    kernel ((f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁
      θM θN hθ hF₀ hF₁ hG b).τ₃) ⟶
      cokernel ((f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁
        θM θN hθ hF₀ hF₁ hG b).τ₁) := by
  let hrow := f.filteredRangeSourceRefinementNativeRow_shortExact F₀ F₁ G hF h₁
  letI := hrow.epi_g
  letI := hrow.mono_f
  exact CategoryTheory.ShortComplex.morphismSnakeCanonicalδ
    (f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁ θM θN hθ hF₀ hF₁ hG b)
    hrow.exact hrow.exact

/-- A vanishing middle kernel defect makes the actual connecting map monic. -/
theorem filteredRangeCoefficientDefectδ_mono (b : B)
    (hzero : IsZero ((kernel (f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁
      θM θN hθ hF₀ hF₁ hG b)).X₂)) :
    Mono (f.filteredRangeCoefficientDefectδ F₀ F₁ G hF h₁
      θM θN hθ hF₀ hF₁ hG b) :=
  (f.filteredRangeCoefficientDefectInput F₀ F₁ G hF h₁ θM θN hθ hF₀ hF₁ hG b).
    mono_δ hzero

/-- A vanishing middle cokernel defect makes the actual connecting map epic. -/
theorem filteredRangeCoefficientDefectδ_epi (b : B)
    (hzero : IsZero ((cokernel (f.filteredRangeSourceRefinementCoefficient F₀ F₁ G hF h₁
      θM θN hθ hF₀ hF₁ hG b)).X₂)) :
    Epi (f.filteredRangeCoefficientDefectδ F₀ F₁ G hF h₁
      θM θN hθ hF₀ hF₁ hG b) :=
  (f.filteredRangeCoefficientDefectInput F₀ F₁ G hF h₁ θM θN hθ hF₀ hF₁ hG b).
    epi_δ hzero

end LinearMap
