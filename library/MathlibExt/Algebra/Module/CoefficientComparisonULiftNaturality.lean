import MathlibExt.Algebra.Module.CoefficientComparisonULiftSequences

/-!
# Actual coefficient sequence morphisms in one fixed carrier category

Take the two original readout squares and the two actual coefficient-observation squares
from `CoefficientComparisonNaturality`. Raw module universes stay independent. Fix a common base
height `uH` once for the whole diagram. The actual height is
\(H=\max(u_H,u_A,u_{A'})\); choosing `uH` above every raw source in a composable
family keeps this one category fixed for the whole family. Both native quotient sequences use the
canonical `ULift.moduleEquiv` coordinates in `ModuleCat.{H} R`.

The three components are the lifted actual lost-kernel map, first observation quotient map,
and second observation quotient map. Their commutative squares are the original kernel
subtype readout and quotient projection square. Down readouts retain the original maps.

Source: native `ModuleCat.shortComplexOfConj`, `ULift.moduleEquiv` and `ShortComplex.Hom`.
-/

noncomputable section

namespace LinearMap

open CategoryTheory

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

/-- The actual original coefficient sequence morphism in the fixed common carrier
category, using the canonical lifted kernel and quotient maps. -/
def coefficientComparisonShortComplexMapCommon.{uR, uA, uA', uB, uB', uC, uC', uH} :
    (coefficientComparisonShortComplexInCarrier.{uR, uA, uB, uC, max uH (max uA uA')} f₀ f₁ r hr) ⟶
      (coefficientComparisonShortComplexInCarrier.{uR, uA', uB', uC', max uH (max uA uA')}
        f₀' f₁' r' hr') where
  τ₁ := ModuleCat.ofHom
    ((ULift.moduleEquiv : ULift.{max uH (max uA uA')} π₁.ker ≃ₗ[R] π₁.ker).symm.toLinearMap.comp
      (k.comp (ULift.moduleEquiv : ULift.{max uH (max uA uA')} π₀.ker ≃ₗ[R] π₀.ker).toLinearMap))
  τ₂ := ModuleCat.ofHom
    ((ULift.moduleEquiv : ULift.{max uH (max uA uA')} (A' ⧸ f₀'.ker) ≃ₗ[R]
      (A' ⧸ f₀'.ker)).symm.toLinearMap.comp
        (q₀.comp (ULift.moduleEquiv : ULift.{max uH (max uA uA')} (A ⧸ f₀.ker) ≃ₗ[R]
          (A ⧸ f₀.ker)).toLinearMap))
  τ₃ := ModuleCat.ofHom
    ((ULift.moduleEquiv : ULift.{max uH (max uA uA')} (A' ⧸ f₁'.ker) ≃ₗ[R]
      (A' ⧸ f₁'.ker)).symm.toLinearMap.comp
        (q₁.comp (ULift.moduleEquiv : ULift.{max uH (max uA uA')} (A ⧸ f₁.ker) ≃ₗ[R]
          (A ⧸ f₁.ker)).toLinearMap))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact congrArg ULift.up (congrArg (fun f => f a.down)
      (coefficientComparisonProjection_naturality f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁))

/-- The common-carrier left component retains the actual original lost-kernel map
after taking its canonical down readout. -/
theorem coefficientComparisonShortComplexMapCommon_τ₁_down
    (a : ULift.{max uH (max uA uA')} π₀.ker) :
    ((coefficientComparisonShortComplexMapCommon.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).τ₁
      a).down = k a.down := rfl

/-- The common-carrier middle component retains the original first observation map
on quotient representatives. -/
theorem coefficientComparisonShortComplexMapCommon_τ₂_down
    (a : ULift.{max uH (max uA uA')} (A ⧸ f₀.ker)) :
    ((coefficientComparisonShortComplexMapCommon.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).τ₂
      a).down = q₀ a.down := rfl

/-- The common-carrier right component retains the original second observation map
on quotient representatives. -/
theorem coefficientComparisonShortComplexMapCommon_τ₃_down
    (a : ULift.{max uH (max uA uA')} (A ⧸ f₁.ker)) :
    ((coefficientComparisonShortComplexMapCommon.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).τ₃
      a).down = q₁ a.down := rfl

end LinearMap
