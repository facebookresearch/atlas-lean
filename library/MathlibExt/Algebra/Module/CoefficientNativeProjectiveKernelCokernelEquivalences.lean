import MathlibExt.Algebra.Module.CoefficientNativeProjectiveKernelRange
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual native kernels and residual quotients in original projective classes

Keep the original projective source quotient, independent raw coefficient worlds and
actual observation squares. The earned original readers map the actual native
connecting kernel and range onto the original projective kernel and range.

Native restriction and quotient equivalence constructors turn those actual image
identities into kernel and residual-quotient equivalences. Their formulas retain
literal original representatives, with no supplied kernel or cokernel comparison.

Source: original kernel/range transport, native `LinearEquiv.ofSubmodules`, and
native `Submodule.Quotient.equiv`.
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

/-- The actual native connecting kernel is linearly equivalent to the original
projective connecting-class kernel. Source: the earned kernel reader's actual
kernel-image equality and native `LinearEquiv.ofSubmodules`. -/
def coefficientNativeProjectiveKernelEquiv.{uR, uA, uA', uB, uB', uC, uC', uH} :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.δ.hom.ker ≃ₗ[R]
      (coefficientComparisonProjectiveConnectingClass
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).ker :=
  (coefficientNativeKernelClassEquiv
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).ofSubmodules _ _
      (coefficientNativeKernelClassEquiv_map_nativeδ_ker
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

/-- The native kernel equivalence retains the original class of each actual native
kernel element. Source: native `ofSubmodules_apply` for the earned kernel reader. -/
theorem coefficientNativeProjectiveKernelEquiv_apply :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ x : S.δ.hom.ker,
      (coefficientNativeProjectiveKernelEquiv
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ x).val =
      coefficientNativeKernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ x.val :=
  fun _ => rfl

/-- The actual native target modulo the native connecting range is linearly
 equivalent to the original quotient modulo its projective connecting range.
Source: the earned quotient reader's actual range-image equality and native
`Submodule.Quotient.equiv`; no cokernel comparison isomorphism is assumed. -/
def coefficientNativeProjectiveCokernelEquiv.{uR, uA, uA', uB, uB', uC, uC', uH} :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (S.L₃.X₁ ⧸ S.δ.hom.range) ≃ₗ[R]
      ((π₁.ker ⧸ k.range) ⧸ (coefficientComparisonProjectiveConnectingClass
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).range) :=
  Submodule.Quotient.equiv _ _
    (coefficientNativeCokernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    (coefficientNativeCokernelClassEquiv_map_nativeδ_range
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

/-- The actual native residual quotient class of \(y\) reads as the original
projective quotient class of \(e_C(y)\). Source: the native quotient equivalence
on the literal quotient representative. -/
theorem coefficientNativeProjectiveCokernelEquiv_mk :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ y : S.L₃.X₁, coefficientNativeProjectiveCokernelEquiv
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (S.δ.hom.range.mkQ y) =
        (coefficientComparisonProjectiveConnectingClass
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).range.mkQ
          (coefficientNativeCokernelClassEquiv
            f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y) := fun _ => rfl

end LinearMap
