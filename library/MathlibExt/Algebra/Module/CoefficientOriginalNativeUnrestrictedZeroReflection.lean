import MathlibExt.Algebra.Module.CoefficientOriginalNativeUnrestrictedExactSequence
import MathlibExt.Algebra.Module.CommonULiftMapReflection
import MathlibExt.Algebra.Homology.ShortComplex.IsomorphicChartReflection

/-!
# Unrestricted original native connecting zero reflection

The original connecting linear map exists for arbitrary coefficient modules, with
no global source section. Its actual original kernel/quotient chart equality reflects
zero of the chosen native connecting map.

Consequently native zero is exactly actual original first-kernel lifting of every
second-kernel class. No source projectivity, flatness or faithful reader is assumed.

Source: earned unrestricted original connecting coordinates, native isomorphic
chart cancellation and the native-exactness original lift criterion.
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

/-- The actual native connecting map is zero precisely when the unrestricted
original connecting linear map is zero. Source: the earned native chart equality,
actual isomorphic chart cancellation and canonical common-ULift zero reflection. -/
theorem coefficientOriginalNativeConnectingClass_zero_iff_nativeδ :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ = 0 ↔ S.δ = 0 := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientConnectingCokernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have h := isomorphicChart_eq_zero_iff eK eC S.δ
  rw [coefficientOriginalNativeConnectingClass_isomorphic_coordinates] at h
  exact (toCommonULiftHom_eq_zero_iff.{uR, uA, uA', uH}
    (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)).symm.trans h

/-- The native connecting map is zero exactly when every original second-kernel
class has an actual first-kernel lift. Source: unrestricted native zero reflection
and the actual native-exactness original lift criterion, without projectivity. -/
theorem coefficientOriginalNativeδ_zero_iff_original_lifts :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.δ = 0 ↔ ∀ x : q₁.ker, ∃ a : q₀.ker, π₀ a.val = x.val := by
  rw [← coefficientOriginalNativeConnectingClass_zero_iff_nativeδ]
  constructor
  · intro h x
    exact (coefficientOriginalNativeConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ x).1 (congrArg (fun f => f x) h)
  · intro h
    apply LinearMap.ext
    intro x
    exact (coefficientOriginalNativeConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ x).2 (h x)

end LinearMap
