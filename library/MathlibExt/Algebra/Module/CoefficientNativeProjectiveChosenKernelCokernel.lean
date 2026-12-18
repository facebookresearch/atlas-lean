import MathlibExt.Algebra.Module.CoefficientNativeProjectiveKernelCokernelEquivalences
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Chosen categorical kernel and cokernel readouts for the projective connecting map

The actual original class readers identify the native connecting kernel and residual
quotient with their original projective classes. Native module-category kernel and
cokernel comparisons now identify the chosen categorical objects with those same
original modules, preserving their inclusion and projection characteristics.

The chosen cokernel projection vanishes exactly when the original quotient class
lies in the actual projective connecting range. No chart, chosen comparison or
faithful reader is supplied as an input.

Source: native module-category kernel/cokernel isomorphisms, earned original class
kernel/quotient equivalences, and native quotient universal properties.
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

variable [hP : Projective (ModuleCat.of R (A ⧸ f₁.ker))]

/-- The actual chosen categorical kernel of the native connecting map is linearly
 equivalent to the original projective-class kernel. Source: native `kernelIsoKer`
and the earned original projective kernel equivalence, not a supplied comparison. -/
def coefficientNativeProjectiveChosenKernelEquiv.{uR, uA, uA', uB, uB', uC, uC', uH} :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    kernel S.δ ≃ₗ[R] (coefficientComparisonProjectiveConnectingClass
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).ker :=
  (ModuleCat.kernelIsoKer (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).δ).toLinearEquiv.trans
      (coefficientNativeProjectiveKernelEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

/-- The chosen categorical cokernel of the native connecting map is linearly
 equivalent to the original quotient modulo its projective connecting range.
Source: native `cokernelIsoRangeQuotient` and the earned original residual quotient equivalence. -/
def coefficientNativeProjectiveChosenCokernelEquiv.{uR, uA, uA', uB, uB', uC, uC', uH} :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    cokernel S.δ ≃ₗ[R] ((π₁.ker ⧸ k.range) ⧸
      (coefficientComparisonProjectiveConnectingClass
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).range) :=
  (ModuleCat.cokernelIsoRangeQuotient
    (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).δ).toLinearEquiv.trans
        (coefficientNativeProjectiveCokernelEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

/-- The chosen kernel inclusion retains its original native-kernel class readout.
Source: native `kernelIsoKer_hom_ker_subtype` and the original restricted equivalence formula. -/
theorem coefficientNativeProjectiveChosenKernelEquiv_inclusion :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ x : kernel S.δ,
      (coefficientNativeProjectiveChosenKernelEquiv
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ x).val =
      coefficientNativeKernelClassEquiv
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (kernel.ι S.δ x) := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  intro x
  have hv := congrArg (fun f => f x) (ModuleCat.kernelIsoKer_hom_ker_subtype S.δ)
  change ((ModuleCat.kernelIsoKer S.δ).hom x).val = kernel.ι S.δ x at hv
  change (coefficientNativeProjectiveKernelEquiv
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ ((ModuleCat.kernelIsoKer S.δ).hom x)).val = _
  rw [coefficientNativeProjectiveKernelEquiv_apply]
  exact congrArg (coefficientNativeKernelClassEquiv
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) hv

/-- The chosen categorical cokernel projection sends a native target element to
its literal original projective residual quotient class. Source: native
`cokernel_π_cokernelIsoRangeQuotient_hom` and the original quotient equivalence
on representatives. -/
theorem coefficientNativeProjectiveChosenCokernelEquiv_projection :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ y : S.L₃.X₁, coefficientNativeProjectiveChosenCokernelEquiv
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (cokernel.π S.δ y) =
        (coefficientComparisonProjectiveConnectingClass
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).range.mkQ
          (coefficientNativeCokernelClassEquiv
            f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y) := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  intro y
  have hv := congrArg (fun f => f y) (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom S.δ)
  change (ModuleCat.cokernelIsoRangeQuotient S.δ).hom (cokernel.π S.δ y) =
    S.δ.hom.range.mkQ y at hv
  change coefficientNativeProjectiveCokernelEquiv
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
      ((ModuleCat.cokernelIsoRangeQuotient S.δ).hom (cokernel.π S.δ y)) = _
  rw [hv, coefficientNativeProjectiveCokernelEquiv_mk]

include hP in
/-- A chosen native cokernel projection vanishes exactly when the original quotient
readout lies in the projective connecting range. Source: the earned chosen cokernel
equivalence, its actual projection characteristic and the native quotient zero criterion. -/
theorem coefficientNativeProjectiveCokernel_projection_zero_iff :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ y : S.L₃.X₁, cokernel.π S.δ y = 0 ↔
      coefficientNativeCokernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y ∈
        (coefficientComparisonProjectiveConnectingClass
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).range := by
  let e := coefficientNativeProjectiveChosenCokernelEquiv
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  intro y
  have hp := coefficientNativeProjectiveChosenCokernelEquiv_projection
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y
  constructor
  · intro hz
    apply Submodule.Quotient.mk_eq_zero.mp
    exact hp.symm.trans (by rw [hz, map_zero])
  · intro hz
    apply e.injective
    exact hp.trans ((Submodule.Quotient.mk_eq_zero.mpr hz).trans e.map_zero.symm)

end LinearMap
