import MathlibExt.Algebra.Module.CoefficientOriginalNativeUnrestrictedZeroReflection

/-!
# Unrestricted original kernel criteria for native connecting monomorphisms

The actual original native connecting class and individual kernel-lift criterion
exist without source projectivity. They detect injectivity by the original projected
first-kernel classes. Earned chart transport then gives the same criterion for
monicity of the actual chosen native connecting map.

Source: unrestricted native exactness, original class lifting, native module mono
criteria, and actual chart injectivity. No desired comparison isomorphism is assumed.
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

/-- The unrestricted original connecting map is injective exactly when all
original first-kernel classes project to zero. Source: the actual native-exactness
original lift criterion, without projectivity or a global linear section. -/
theorem coefficientOriginalNativeConnectingClass_injective_iff :
    Function.Injective (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) ↔
      ∀ a : q₀.ker, π₀ a.val = 0 := by
  let D := coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  constructor
  · intro h a
    have hn := congrArg (fun f => f a.val)
      (coefficientComparisonProjection_naturality
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    change π₁ (q₀ a.val) = q₁ (π₀ a.val) at hn
    have hk : q₁ (π₀ a.val) = 0 := hn.symm.trans (by rw [a.property, map_zero])
    let x : q₁.ker := ⟨π₀ a.val, hk⟩
    have hx : D x = 0 := (coefficientOriginalNativeConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ x).2 ⟨a, rfl⟩
    exact congrArg Subtype.val (h (hx.trans D.map_zero.symm))
  · intro h x y hxy
    have hz : D (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rcases (coefficientOriginalNativeConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (x - y)).1 hz with ⟨a, ha⟩
    apply Subtype.ext
    exact sub_eq_zero.mp (ha.symm.trans (h a))

/-- The chosen native connecting map is monic exactly when all actual original
first-kernel classes project to zero. Source: the earned unrestricted class-chart
identity, native module injectivity and the actual original lift criterion. -/
theorem coefficientOriginalNativeδ_mono_iff_original_kernel_zero :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    Mono S.δ ↔ ∀ a : q₀.ker, π₀ a.val = 0 := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientConnectingCokernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have hc := coefficientOriginalNativeConnectingClass_isomorphic_coordinates
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have hm := isomorphicChart_mono_iff eK eC S.δ
  rw [hc] at hm
  exact hm.symm.trans (((ModuleCat.mono_iff_injective _).trans
    (toCommonULiftHom_injective_iff.{uR, uA, uA', uH}
      (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁))).trans
    (coefficientOriginalNativeConnectingClass_injective_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁))

end LinearMap
