import MathlibExt.Algebra.Module.CoefficientOriginalNativeUnrestrictedExactSequence

/-!
# The unrestricted original class sequence is the actual native connecting piece

Keep the arbitrary original coefficient modules and actual readout squares. Native
kernel and quotient charts identify all three terms of the unrestricted original
kernel-class complex with the actual chosen connecting piece.

The original projection and unrestricted native connecting class satisfy both
comparison characteristics. Their concrete complex is therefore isomorphic to the
native piece, and its middle homology is zero by earned exactness. No source
projectivity, global linear section or desired comparison is an input.

Source: original kernel chart characteristics, native connecting class coordinates,
`ShortComplex.isoMk`, and exactness of the unrestricted original class pair.
-/

noncomputable section

namespace LinearMap

open CategoryTheory CategoryTheory.Limits

universe uR uA uA' uB uB' uC uC' uH

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {A' : Type uA'} [AddCommGroup A'] [Module R A']
  {B : Type uB} [AddCommGroup B] [Module R B]
  {B' : Type uB'} [AddCommGroup B'] [Module R B']
  {C : Type uC} [AddCommGroup C] [Module R C]
  {C' : Type uC'} [AddCommGroup C'] [Module R C']
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (hr : r.comp f₀ = f₁)
  (f₀' : A' →ₗ[R] B') (f₁' : A' →ₗ[R] C') (r' : B' →ₗ[R] C') (hr' : r'.comp f₀' = f₁')
  (τ : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C')
  (h₀ : f₀'.comp τ = β.comp f₀) (h₁ : f₁'.comp τ = γ.comp f₁)

local notation "π₀" => (coefficientComparisonProjection f₀ f₁ r hr)
local notation "π₁" => (coefficientComparisonProjection f₀' f₁' r' hr')
local notation "q₀" => (coefficientObservationQuotientMap f₀ f₀' τ β h₀)
local notation "q₁" => (coefficientObservationQuotientMap f₁ f₁' τ γ h₁)
local notation "k" => (coefficientComparisonKernelMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

/-- The unrestricted original kernel-class complex identifies with the actual
chosen native connecting piece. Its three component isomorphisms and both map
characteristics were earned from original universal properties; no source
projectivity, global section or desired complex comparison is supplied. -/
def coefficientOriginalNativeKernelClassComplexIso.{uR, uA, uA', uB, uB', uC, uC', uH} :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    coefficientOriginalNativeKernelClassComplex.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ ≅ S.L₁' := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let e₀ := coefficientConnectingFirstKernelChartIso
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientConnectingCokernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  refine ShortComplex.isoMk e₀ eK eC.symm
    (coefficientConnectingFirstKernelChartIso_projection
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) ?_
  have h := congrArg (fun f => f ≫ eC.inv)
    (coefficientOriginalNativeConnectingClass_isomorphic_coordinates
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
  simpa only [Category.assoc, Iso.hom_inv_id, comp_id] using h

/-- Every unrestricted original kernel-class complex has zero actual native
homology at its middle term. Source: its earned exactness, without source
projectivity or an expected homology outcome hypothesis. -/
theorem coefficientOriginalNativeKernelClassComplex_homology_isZero :
    IsZero (coefficientOriginalNativeKernelClassComplex.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).homology := by
  let T := coefficientOriginalNativeKernelClassComplex.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  exact T.exact_iff_isZero_homology.1
    (coefficientOriginalNativeKernelClassComplex_exact
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

end LinearMap
