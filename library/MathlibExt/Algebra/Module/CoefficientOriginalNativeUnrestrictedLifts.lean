import MathlibExt.Algebra.Module.CoefficientOriginalNativeConnectingClass

/-!
# Original unrestricted connecting classes detect actual kernel lifts

The original coefficient diagram is arbitrary over an arbitrary ring. Native kernel
charts identify its original first/right kernels with the chosen connecting piece.
Their original quotient projection commutes with that native piece.

Native exactness then proves the actual individual original kernel-lift criterion
for the unrestricted connecting map. Only individual lifts are used; a global
linear section or source-quotient projectivity is not required.

Source: native `SnakeInput.L₁'_exact`, native module-category elementwise exactness,
and the earned original first-kernel projection chart characteristic.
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

/-- The chosen native first-kernel projection reads as the actual original
restricted kernel projection, through the earned inverse kernel coordinates.
Source: the original first/right kernel chart projection characteristic and native
inverse identities; no source section or projectivity is used. -/
theorem coefficientOriginalNativeKernelProjection_readout :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.L₀.g ≫ (coefficientConnectingKernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).inv =
      (coefficientConnectingFirstKernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).inv ≫
        toCommonULiftHom.{uR, uA, uA, max uH (max uA uA')}
          (coefficientConnectingOriginalKernelProjection
            f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) := by
  let e₀ := coefficientConnectingFirstKernelChartIso
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have h := congrArg (fun f => e₀.inv ≫ f ≫ eK.inv)
    (coefficientConnectingFirstKernelChartIso_projection
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, comp_id] using h

/-- The unrestricted original native connecting class vanishes exactly when an
actual original first-kernel lift exists. Source: native exactness of the chosen
connecting piece and the earned original kernel projection readout. Projectivity,
a global linear section, and a desired chart comparison are not hypotheses. -/
theorem coefficientOriginalNativeConnectingClass_lift_iff (x : q₁.ker) :
    coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ x = 0 ↔
      ∃ a : q₀.ker, π₀ a.val = x.val := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let e₀ := coefficientConnectingFirstKernelChartIso
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientConnectingCokernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let rC := eC.toLinearEquiv.trans
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} (π₁.ker ⧸ k.range) ≃ₗ[R]
      (π₁.ker ⧸ k.range))
  let P := coefficientConnectingOriginalKernelProjection
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  constructor
  · intro hx
    have hd : S.δ (eK.hom (ULift.up x)) = 0 := by
      apply rC.injective
      exact hx.trans rC.map_zero.symm
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff S.L₁').1 S.L₁'_exact
      (eK.hom (ULift.up x)) hd
    let a₀ : q₀.ker := (e₀.inv a).down
    have hread := congrArg (fun f => (f a).down)
      (coefficientOriginalNativeKernelProjection_readout
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    change (eK.inv (S.L₀.g a)).down = P a₀ at hread
    rw [ha] at hread
    have hi : eK.inv (eK.hom (ULift.up x)) = ULift.up x :=
      eK.toLinearEquiv.symm_apply_apply (ULift.up x)
    rw [hi] at hread
    exact ⟨a₀, congrArg Subtype.val hread.symm⟩
  · rintro ⟨a, ha⟩
    have hp : P a = x := Subtype.ext ha
    let y := e₀.hom (ULift.up a)
    have hproj := congrArg (fun f => f (ULift.up a))
      (coefficientConnectingFirstKernelChartIso_projection
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    change S.L₀.g y = eK.hom (ULift.up (P a)) at hproj
    rw [hp] at hproj
    have hz := congrArg (fun f => f y) S.L₀_g_δ
    change S.δ (S.L₀.g y) = 0 at hz
    rw [hproj] at hz
    exact (congrArg rC hz).trans rC.map_zero

end LinearMap
