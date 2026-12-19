import MathlibExt.Algebra.Module.CoefficientConnectingNativeValues

/-!
# Exactness of the actual original coefficient kernel-class sequence

Fix the two readout squares, their original coefficient maps, and a section of the
source quotient projection. In one common module category, the native sequence
\(\ker q_0\to\ker q_1\to\operatorname{coker}k\) uses the actual restricted quotient
projection and original connecting class. Their exactness follows from the earned
kernel-class lift criterion, without a last epimorphism or coefficient flatness premise.

Source: the actual original quotient square, the raw connecting-class lift criterion,
and native transport of a concrete exact pair through canonical module equivalences.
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

/-- The actual projection restricts to a map of original coefficient kernels,
\(P:\ker q_0\to\ker q_1\), sending \(a\) to \(\pi_0(a)\).
Source: the earned original quotient square \(q_1\pi_0=\pi_1q_0\). -/
def coefficientConnectingOriginalKernelProjection : q₀.ker →ₗ[R] q₁.ker where
  toFun a := ⟨π₀ a, by
    have h := congrArg (fun f => f a.val)
      (coefficientComparisonProjection_naturality
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    change π₁ (q₀ a.val) = q₁ (π₀ a.val) at h
    exact h.symm.trans (by rw [a.property, map_zero])⟩
  map_add' a b := Subtype.ext (π₀.map_add a.val b.val)
  map_smul' c a := Subtype.ext (π₀.map_smul c a.val)

/-- The restricted original projection has the literal raw quotient readout
\(P(a).val=\pi_0(a.val)\). Source: its original subtype construction. -/
theorem coefficientConnectingOriginalKernelProjection_apply (a : q₀.ker) :
    (coefficientConnectingOriginalKernelProjection
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ a).val = π₀ a.val := rfl

variable (σ : A ⧸ f₁.ker →ₗ[R] A ⧸ f₀.ker) (hσ : π₀.comp σ = LinearMap.id)

/-- The original connecting class kills every actual projected first-kernel class:
\(\Delta_\sigma\circ P=0\). Source: the earned raw lifting criterion, with the
original class \(a\) itself as its lift. -/
theorem coefficientConnectingOriginalKernelProjection_comp_class :
    (coefficientComparisonConnectingClass
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ).comp
        (coefficientConnectingOriginalKernelProjection
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) = 0 := by
  apply LinearMap.ext
  intro a
  exact (coefficientComparisonConnectingClass_lift_iff
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ
    (coefficientConnectingOriginalKernelProjection
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ a)).2 ⟨a, rfl⟩

/-- The original kernel projection and actual connecting class are exact:
\(\ker\Delta_\sigma=\operatorname{im}P\). Source: the original lift criterion
and subtype extensionality; no surjectivity of \(\Delta_\sigma\) is asserted. -/
theorem coefficientConnectingOriginalKernelProjection_class_exact :
    Function.Exact
      (coefficientConnectingOriginalKernelProjection
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
      (coefficientComparisonConnectingClass
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ) := by
  intro x
  constructor
  · intro hx
    rcases (coefficientComparisonConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x).1 hx with ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    exact (coefficientComparisonConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ
      (coefficientConnectingOriginalKernelProjection
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ a)).2 ⟨a, rfl⟩

/-- In the fixed common module category, the actual original sequence is
\(\ker q_0\xrightarrow{P}\ker q_1\xrightarrow{\Delta_\sigma}\operatorname{coker}k\).
Its terms and maps use the canonical common-ULift equivalences.
Source: the original projected-kernel map and the earned connecting composite zero. -/
def coefficientConnectingOriginalKernelClassComplex.{uR, uA, uA', uB, uB', uC, uC', uH} :
    ShortComplex (ModuleCat.{max uH (max uA uA')} R) :=
  ModuleCat.shortComplexOfConj
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} q₀.ker ≃ₗ[R] q₀.ker)
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} q₁.ker ≃ₗ[R] q₁.ker)
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} (π₁.ker ⧸ k.range) ≃ₗ[R]
      (π₁.ker ⧸ k.range))
    (coefficientConnectingOriginalKernelProjection
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    (coefficientComparisonConnectingClass
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)
    (coefficientConnectingOriginalKernelProjection_comp_class
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)

/-- The original kernel-class complex is exact at \(\ker q_1\) in the actual
common carrier category. Source: native `shortComplexOfConj_exact` applied to the
earned original lifting exactness. No flatness or exact coefficient functor is used. -/
theorem coefficientConnectingOriginalKernelClassComplex_exact :
    (coefficientConnectingOriginalKernelClassComplex.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ).Exact :=
  ModuleCat.shortComplexOfConj_exact
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} q₀.ker ≃ₗ[R] q₀.ker)
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} q₁.ker ≃ₗ[R] q₁.ker)
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} (π₁.ker ⧸ k.range) ≃ₗ[R]
      (π₁.ker ⧸ k.range))
    (coefficientConnectingOriginalKernelProjection
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    (coefficientComparisonConnectingClass
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)
    (coefficientConnectingOriginalKernelProjection_class_exact
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)

end LinearMap
