import MathlibExt.Algebra.Module.CoefficientNativeOriginalClassEquivalences
import MathlibExt.Algebra.Module.CoefficientConnectingNativeProjectiveReadouts

/-!
# Original projective classes of chosen native connecting elements

Keep the arbitrary ring, independent raw coefficient worlds and original observation
squares. Projectivity of the original source second quotient earns the actual section.
The original kernel and cokernel class readers are canonical earned equivalences.

A native kernel element therefore has its original projective connecting class without
manual section or chart arguments. The native square and reconstruction recover its
actual chosen connecting value, retaining the original native sign.

Source: actual original projective sections, native connecting value normalization,
and the earned original class equivalences.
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

/-- The original native projective reader sends a chosen native kernel element to
its actual original projective connecting class. The original quotient's projectivity
earns the section, and the kernel reader is an earned equivalence.
Source: the actual projective connecting class and canonical original class readout. -/
def coefficientNativeProjectiveConnectingReader.{uR, uA, uA', uB, uB', uC, uC', uH} :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.L₀.X₃ →ₗ[R] π₁.ker ⧸ k.range :=
  (coefficientComparisonProjectiveConnectingClass
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).comp
      (coefficientNativeKernelClassEquiv
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).toLinearMap

/-- The actual native connecting value in original quotient classes is the canonical
projective reader: \(e_C\circ\delta=\Delta_P\circ e_K\).
Both original class readers are earned, and no manual section or chart is supplied.
Source: the projective section and the native original-value normalization. -/
theorem coefficientNativeProjectiveConnectingReader_native_square :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientNativeCokernelClassEquiv
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).toLinearMap.comp S.δ.hom =
      coefficientNativeProjectiveConnectingReader
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientNativeKernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientNativeCokernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  apply LinearMap.ext
  intro y
  have hv := coefficientConnectingNativeδ_original_value
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientComparisonProjectiveSection f₀ f₁ r hr)
    (coefficientComparisonProjectiveSection_comp f₀ f₁ r hr) (eK y)
  change eC (S.δ (eK.symm (eK y))) =
    coefficientNativeProjectiveConnectingReader
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y at hv
  rw [eK.symm_apply_apply] at hv
  exact hv

/-- Every chosen native connecting value is reconstructed from the actual original
projective class: \(\delta(y)=e_C^{-1}(D_P(y))\).
Source: the earned quotient reader equivalence and its native square. -/
theorem coefficientNativeProjectiveConnectingReader_reconstruct :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ y : S.L₀.X₃, S.δ y =
      (coefficientNativeCokernelClassEquiv
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).symm
        (coefficientNativeProjectiveConnectingReader
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y) := by
  let eC := coefficientNativeCokernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  intro y
  apply eC.injective
  simpa only [eC.apply_symm_apply] using congrArg (fun f => f y)
    (coefficientNativeProjectiveConnectingReader_native_square
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

end LinearMap
