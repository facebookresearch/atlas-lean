import MathlibExt.Algebra.Module.CoefficientConnectingNativeValues
import MathlibExt.Algebra.Module.CoefficientNativeOriginalClassEquivalences
import MathlibExt.Algebra.Module.CoefficientConnectingExactSequenceCharts

/-!
# Unrestricted original native connecting classes

Fix an arbitrary ring, independent original coefficient modules and the actual
readout and coefficient squares. Native short exact quotient rows always construct
their actual snake input. The original kernel and quotient charts are earned from
their actual universal properties, regardless of projectivity.

Consequently the native connecting map defines an original connecting linear map
without a global source section. When an actual section or projective source quotient
is available, the original section/projective formula is an earned specialization.

Source: actual native snake maps, original kernel/quotient uniqueness, and the
already-earned original section/native value comparison.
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

/-- The actual original connecting linear map is defined for arbitrary modules,
without projectivity or a source section. Its kernel embedding and quotient readout
are the earned native original charts. Source: the actual native snake map and
native isomorphism-to-linear-equivalence conversion. -/
def coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH} :
    q₁.ker →ₗ[R] π₁.ker ⧸ k.range := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  exact (coefficientNativeCokernelClassEquiv.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).toLinearMap.comp
      (S.δ.hom.comp (coefficientNativeKernelClassEquiv.{uR, uA, uA', uB, uB', uC, uC', uH}
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).symm.toLinearMap)

/-- The unrestricted original connecting value is the literal native value in the
actual original coordinates. Source: its actual kernel embedding and quotient readout. -/
theorem coefficientOriginalNativeConnectingClass_apply (x : q₁.ker) :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ x =
      ((coefficientConnectingCokernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom
        (S.δ ((coefficientConnectingKernelChartIso
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom (ULift.up x)))).down := rfl

/-- Any actual original source section gives the same unrestricted native class.
Source: the already-earned original section/native connecting value equality,
not an assumed chart comparison or desired connecting-map equality. -/
theorem coefficientOriginalNativeConnectingClass_eq_section
    (σ : A ⧸ f₁.ker →ₗ[R] A ⧸ f₀.ker) (hσ : π₀.comp σ = LinearMap.id) :
    coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ =
      coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ := by
  apply LinearMap.ext
  intro x
  exact coefficientConnectingNativeδ_original_value
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x

/-- When the original source quotient is projective, its canonical projective class
is the unrestricted original native connecting class. Source: the actual projective
section and the earned section comparison; projectivity is needed only for this specialization. -/
theorem coefficientOriginalNativeConnectingClass_eq_projective
    [Projective (ModuleCat.of R (A ⧸ f₁.ker))] :
    coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ =
      coefficientComparisonProjectiveConnectingClass
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ :=
  coefficientOriginalNativeConnectingClass_eq_section
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientComparisonProjectiveSection f₀ f₁ r hr)
    (coefficientComparisonProjectiveSection_comp f₀ f₁ r hr)

end LinearMap
