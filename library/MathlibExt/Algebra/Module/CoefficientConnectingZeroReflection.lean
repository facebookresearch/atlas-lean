import MathlibExt.Algebra.Module.CoefficientConnectingNativeChartIsomorphisms
import MathlibExt.Algebra.Module.CommonULiftMapReflection
import MathlibExt.Algebra.Homology.ShortComplex.IsomorphicChartReflection

/-!
# Actual native connecting zero reflection in original coefficient classes

The two original chart isomorphisms are earned from kernel/cokernel universal properties.
The native connecting map in those charts equals the original raw connecting class.
Consequently zero of the native map is equivalent to zero of the actual raw class map,
which in turn is exactly the original kernel-class lifting criterion.

Source: original chart characteristics, native cancellation and coefficient connecting exactness.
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
local notation "q₁" => (coefficientObservationQuotientMap f₁ f₁' τ γ h₁)
local notation "k" => (coefficientComparisonKernelMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

variable (σ : A ⧸ f₁.ker →ₗ[R] A ⧸ f₀.ker) (hσ : π₀.comp σ = LinearMap.id)

/-- The actual chosen native connecting map is zero exactly when the original raw
coefficient connecting class is zero. Both isomorphic charts were earned independently. -/
theorem coefficientConnectingNativeδ_eq_zero_iff_raw :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.δ = 0 ↔
      coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ = 0 := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientConnectingCokernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have hc := coefficientConnectingRawClass_eq_nativeδ_isomorphicCharts
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ
  have hz := isomorphicChart_eq_zero_iff eK eC S.δ
  have hr := toCommonULiftHom_eq_zero_iff.{uR, uA, uA', uH}
    (coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)
  rw [hc] at hz
  exact hz.symm.trans hr

include hσ in
/-- The native connecting map is zero exactly when every original target-kernel class
has its actual source coefficient lift through the first observation kernel. -/
theorem coefficientConnectingNativeδ_eq_zero_iff_original_lifts :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.δ = 0 ↔ ∀ x : q₁.ker, ∃ a :
      (coefficientObservationQuotientMap f₀ f₀' τ β h₀).ker, π₀ a = x.val := by
  rw [coefficientConnectingNativeδ_eq_zero_iff_raw f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ]
  constructor
  · intro h x
    apply (coefficientComparisonConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x).1
    exact congrArg (fun f => f x) h
  · intro h
    apply LinearMap.ext
    intro x
    exact (coefficientComparisonConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x).2 (h x)

end LinearMap
