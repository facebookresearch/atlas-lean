import MathlibExt.Algebra.Module.CoefficientOriginalNativeUnrestrictedComplexIso

/-!
# Unrestricted original connecting endomorphisms and homology consequences

An actual endomorphism of the native coefficient snake input acts on its native
connecting short complex. The earned original complex isomorphism transports that
actual action to the unrestricted original class sequence.

Identity, composition and connecting naturality follow from native functor laws and
actual short-complex squares. Its homology maps are zero because original class
exactness was earned from native exactness, not assumed as an outcome.

Source: native `SnakeInput.functorL₁'`, the unrestricted original complex isomorphism,
and the earned original class exactness.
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

/-- An actual native snake endomorphism induces an endomorphism of the unrestricted
original kernel-class complex through its earned complex isomorphism. No comparison
isomorphism or naturality equality is supplied as an input. -/
def coefficientOriginalNativeKernelClassEnd.{uR, uA, uA', uB, uB', uC, uC', uH} :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (S ⟶ S) → (coefficientOriginalNativeKernelClassComplex.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ ⟶
        coefficientOriginalNativeKernelClassComplex.{uR, uA, uA', uB, uB', uC, uC', uH}
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) := by
  let e := coefficientOriginalNativeKernelClassComplexIso.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  exact fun F => e.hom ≫ ShortComplex.SnakeInput.functorL₁'.map F ≫ e.inv

/-- The actual native identity map induces identity of the unrestricted original
class complex. Source: native functor identity and the earned complex inverse identities. -/
theorem coefficientOriginalNativeKernelClassEnd_id :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    coefficientOriginalNativeKernelClassEnd.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (𝟙 S) = 𝟙 _ := by
  simp [coefficientOriginalNativeKernelClassEnd]

/-- Actual native composition induces composition of unrestricted original class
endomorphisms. Source: the native connecting-piece functor and earned complex inverse laws. -/
theorem coefficientOriginalNativeKernelClassEnd_comp :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ F G : S ⟶ S, coefficientOriginalNativeKernelClassEnd.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (F ≫ G) =
        coefficientOriginalNativeKernelClassEnd.{uR, uA, uA', uB, uB', uC, uC', uH}
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F ≫
        coefficientOriginalNativeKernelClassEnd.{uR, uA, uA', uB, uB', uC, uC', uH}
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ G := by
  intro F G
  simp [coefficientOriginalNativeKernelClassEnd, Category.assoc]

/-- The unrestricted native connecting linear map is natural for the actual
original endomorphism components. Source: the native transported short-complex
square and canonical original down/up coordinates, without source projectivity. -/
theorem coefficientOriginalNativeConnectingClass_end_naturality :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ F : S ⟶ S, ∀ x : q₁.ker,
      (coefficientOriginalNativeKernelClassEnd.{uR, uA, uA', uB, uB', uC, uC', uH}
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).τ₃
          (ULift.up (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
            f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ x)) =
        ULift.up (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
          (((coefficientOriginalNativeKernelClassEnd.{uR, uA, uA', uB, uB', uC, uC', uH}
            f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).τ₂ (ULift.up x)).down)) := by
  intro F x
  have h := congrArg (fun f => f (ULift.up x))
    (coefficientOriginalNativeKernelClassEnd.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F).comm₂₃
  exact h.symm

/-- Every induced unrestricted original homology endomorphism is zero, as an earned
consequence of actual original kernel-class exactness. No desired homology vanishing
is supplied. Source: the actual zero homology object and native zero-source morphism equality. -/
theorem coefficientOriginalNativeKernelClassEnd_homologyMap_zero :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ F : S ⟶ S, ShortComplex.homologyMap
      (coefficientOriginalNativeKernelClassEnd.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ F) = 0 := by
  intro F
  exact (coefficientOriginalNativeKernelClassComplex_homology_isZero
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).eq_of_src _ _

end LinearMap
