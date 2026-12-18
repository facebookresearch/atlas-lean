import MathlibExt.Algebra.Module.CoefficientComparisonSnakeInput
import MathlibExt.Algebra.Module.CoefficientComparisonConnectingClasses
import MathlibExt.Algebra.Module.CommonULiftKernelCokernelCharts
import MathlibExt.Algebra.Homology.ShortComplex.SnakeOriginalChartCompatibility

/-!
# Original coefficient connecting classes in chosen native snake coordinates

Use the two original readout squares and the actual coefficient-observation squares.
Fix \(H=\max(u_H,u_A,u_{A'})\) for the entire diagram. The original kernel inclusion
\(\ker q_1\to A/\ker f_1\), cokernel projection \(\ker\pi_1\to\operatorname{coker}k\),
and the actual section lifts become native morphisms through canonical `ULift` coordinates.

The original section equation earns the right lift square; the actual lost-kernel lift
earns the left lift square. Native `SnakeInput.δ_eq`, after the chosen kernel lift and
cokernel descent, therefore gives the original raw connecting class. The equality is a
conclusion, and no chart-isomorphism or connecting-map equality is a hypothesis.

Source: the actual coefficient snake input, common-ULift kernel/cokernel pairs, and native
kernel-fork/cokernel-cofork universality and `δ_eq`.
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

/-- The original kernel coordinate is the common-carrier native raw kernel inclusion. -/
def coefficientConnectingKernelCoordinate :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ModuleCat.of R (ULift.{max uH (max uA uA')} q₁.ker) ⟶ S.L₁.X₃ := by
  exact (commonULiftKernelComplex.{uR, uA, uA', uH} q₁).f

/-- The original quotient coordinate is the common-carrier native raw cokernel projection. -/
def coefficientConnectingCokernelCoordinate :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.L₂.X₁ ⟶ ModuleCat.of R (ULift.{max uH (max uA uA')} (π₁.ker ⧸ k.range)) := by
  exact (commonULiftCokernelComplex.{uR, uA, uA', uH} k).g

/-- The original kernel-coordinate equation is earned from the actual raw kernel pair. -/
theorem coefficientConnectingKernelCoordinate_zero :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    coefficientConnectingKernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ ≫
      S.v₁₂.τ₃ = 0 := by
  exact (commonULiftKernelComplex.{uR, uA, uA', uH} q₁).zero

/-- The original cokernel-coordinate equation is earned from the actual raw quotient pair. -/
theorem coefficientConnectingCokernelCoordinate_zero :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.v₁₂.τ₁ ≫ coefficientConnectingCokernelCoordinate
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ = 0 := by
  exact (commonULiftCokernelComplex.{uR, uA, uA', uH} k).zero

variable (σ : A ⧸ f₁.ker →ₗ[R] A ⧸ f₀.ker) (hσ : π₀.comp σ = LinearMap.id)

/-- The actual original right lift, in the fixed common carrier coordinates. -/
def coefficientConnectingRightLift :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ModuleCat.of R (ULift.{max uH (max uA uA')} q₁.ker) ⟶ S.L₁.X₂ := by
  exact toCommonULiftHom.{uR, uA, uA, max uH (max uA uA')} (σ.comp q₁.ker.subtype)

/-- The actual original left kernel lift, in the fixed common carrier coordinates. -/
def coefficientConnectingLeftLift :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ModuleCat.of R (ULift.{max uH (max uA uA')} q₁.ker) ⟶ S.L₂.X₁ := by
  exact toCommonULiftHom.{uR, uA, uA', uH}
    (coefficientComparisonSectionKernelLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)

/-- The original connecting-class morphism is the actual raw quotient map in common coordinates. -/
def coefficientConnectingRawClassHom :
    ModuleCat.of R (ULift.{max uH (max uA uA')} q₁.ker) ⟶
      ModuleCat.of R (ULift.{max uH (max uA uA')} (π₁.ker ⧸ k.range)) :=
  toCommonULiftHom.{uR, uA, uA', uH}
    (coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)

include hσ in
/-- The original section equation earns the actual right square for the native snake lifts. -/
theorem coefficientConnectingRightLift_square :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    coefficientConnectingRightLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ ≫ S.L₁.g =
      coefficientConnectingKernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  exact congrArg (fun f => f x.down.val) hσ

/-- The actual original kernel lift earns the left square for the native snake lifts. -/
theorem coefficientConnectingLeftLift_square :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    coefficientConnectingLeftLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ ≫ S.L₂.f =
      coefficientConnectingRightLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ ≫ S.v₁₂.τ₂ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The original raw connecting class is exactly the actual left lift followed by its
raw cokernel coordinate, in the same common carrier category. -/
theorem coefficientConnectingLeftLift_cokernelCoordinate :
    coefficientConnectingLeftLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ ≫
        coefficientConnectingCokernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ =
      coefficientConnectingRawClassHom f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The actual raw coefficient connecting class equals the chosen native snake map in
the original kernel-lift and cokernel-descent coordinates. The two needed squares were earned. -/
theorem coefficientConnectingRawClass_eq_nativeδ :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (S.h₀τ₃.lift'
        (coefficientConnectingKernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
        (coefficientConnectingKernelCoordinate_zero f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)).val ≫
      S.δ ≫ (S.h₃τ₁.desc'
        (coefficientConnectingCokernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
        (coefficientConnectingCokernelCoordinate_zero f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)).val =
      coefficientConnectingRawClassHom f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have hc := ShortComplex.SnakeInput.originalKernelLift_cokernelDesc_δ S
    (coefficientConnectingKernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    (coefficientConnectingKernelCoordinate_zero f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    (coefficientConnectingCokernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    (coefficientConnectingCokernelCoordinate_zero f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    (coefficientConnectingRightLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ)
    (coefficientConnectingLeftLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)
    (coefficientConnectingRightLift_square f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)
    (coefficientConnectingLeftLift_square f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)
  exact hc.trans
    (coefficientConnectingLeftLift_cokernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)

end LinearMap
