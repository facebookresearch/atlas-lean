import MathlibExt.Algebra.Module.CoefficientNativeProjectiveConnectingReader

/-!
# Native zero reflection by actual original projective classes

The original second quotient is projective in its own carrier category. Its actual
section and the earned original kernel/cokernel class equivalences give the canonical
projective reader of chosen native elements.

The reader and native connecting map have identical zero loci and actual kernels.
Their vanishing is exactly original first-kernel class lifting. The argument uses
actual equivalence injectivity and original projective lifts, not coefficient
flatness or an assumed faithful reader.

Source: the native projective square, earned class equivalences, and the original
projective connecting-class lift criterion.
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

/-- An original projective class of a chosen native element vanishes exactly when
its actual native connecting value vanishes. Source: the earned quotient reader's
injectivity and the canonical projective native square. -/
theorem coefficientNativeProjectiveConnectingReader_eq_zero_iff_native_value :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ y : S.L₀.X₃, coefficientNativeProjectiveConnectingReader
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y = 0 ↔ S.δ y = 0 := by
  let eC := coefficientNativeCokernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  intro y
  have hv := congrArg (fun f => f y)
    (coefficientNativeProjectiveConnectingReader_native_square
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
  constructor
  · intro hz
    apply eC.injective
    simpa using hv.trans hz
  · intro hz
    simpa only [hz, map_zero] using hv.symm

/-- The entire canonical original native class reader is zero exactly when the
chosen native connecting morphism is zero. Source: pointwise native class zero
reflection and extensionality of actual module morphisms. -/
theorem coefficientNativeProjectiveConnectingReader_eq_zero_iff_nativeδ :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    coefficientNativeProjectiveConnectingReader
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ = 0 ↔ S.δ = 0 := by
  constructor
  · intro hz
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    exact (coefficientNativeProjectiveConnectingReader_eq_zero_iff_native_value
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y).1 (congrArg (fun f => f y) hz)
  · intro hz
    apply LinearMap.ext
    intro y
    exact (coefficientNativeProjectiveConnectingReader_eq_zero_iff_native_value
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y).2 (congrArg (fun f => f y) hz)

/-- The canonical original native class reader has the actual chosen native kernel
\(\ker D_P=\ker\delta\), as submodules of the same native source.
Source: individual native class zero reflection; no faithful coefficient functor is used. -/
theorem coefficientNativeProjectiveConnectingReader_ker_eq_nativeδ_ker :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientNativeProjectiveConnectingReader
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).ker = S.δ.hom.ker := by
  apply Submodule.ext
  intro y
  exact coefficientNativeProjectiveConnectingReader_eq_zero_iff_native_value
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y

/-- The canonical class of a chosen native element vanishes precisely when its
original kernel readout has an actual first-observation kernel lift. Source: the
original projective class lift criterion and the earned native kernel reader. -/
theorem coefficientNativeProjectiveConnectingReader_original_lift_iff :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ y : S.L₀.X₃, coefficientNativeProjectiveConnectingReader
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y = 0 ↔
        ∃ a : q₀.ker, π₀ a.val = (coefficientNativeKernelClassEquiv
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y).val := fun y =>
  coefficientComparisonProjectiveConnectingClass_lift_iff
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientNativeKernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y)

include hP in
/-- A chosen native connecting value vanishes precisely when its original kernel
class has an actual first-observation lift. Source: canonical projective class zero
reflection and original kernel lifting; no manual section or chart hypothesis occurs. -/
theorem coefficientNativeProjective_native_value_zero_iff_original_lift :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ y : S.L₀.X₃, S.δ y = 0 ↔
      ∃ a : q₀.ker, π₀ a.val = (coefficientNativeKernelClassEquiv
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y).val := fun y =>
  (coefficientNativeProjectiveConnectingReader_eq_zero_iff_native_value
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y).symm.trans
      (coefficientNativeProjectiveConnectingReader_original_lift_iff
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y)

end LinearMap
