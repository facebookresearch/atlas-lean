import MathlibExt.Algebra.Module.CoefficientConnectingOriginalExactSequence

/-!
# The original kernel-class exact sequence in the native connecting piece

Keep the original coefficient squares and fixed common carrier height. The raw kernel
\(\ker q_0\) has an earned chart to the native middle kernel term, just as
\(\ker q_1\) has its earned right chart. Their actual projection square follows from
native kernel inclusion cancellation. The quotient chart then identifies the entire
original class sequence with the chosen native connecting short complex.

Source: common-ULift kernel universality, native short-complex squares, the earned
connecting-chart equality, and native `ShortComplex.isoMk`.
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

/-- The first original coefficient kernel also identifies with the actual chosen
native middle kernel term, \(\ker q_0\cong S.L_0.X_2\). Source: the common raw
kernel universal property and the native `h₀τ₂` kernel cone. -/
def coefficientConnectingFirstKernelChartIso :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ModuleCat.of R (ULift.{max uH (max uA uA')} q₀.ker) ≅ S.L₀.X₂ :=
  (commonULiftKernelIsLimit.{uR, uA, uA', uH} q₀).conePointUniqueUpToIso
    (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).h₀τ₂

/-- The first original kernel chart retains its actual inclusion:
\(S.v_{01,2}\circ e_0=(\ker q_0\hookrightarrow A/\ker f_0)^\uparrow\).
Source: native limit-chart uniqueness. -/
theorem coefficientConnectingFirstKernelChartIso_hom_comp :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientConnectingFirstKernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom ≫ S.v₀₁.τ₂ =
      (commonULiftKernelComplex.{uR, uA, uA', uH} q₀).f :=
  (commonULiftKernelIsLimit.{uR, uA, uA', uH} q₀).conePointUniqueUpToIso_hom_comp
    (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).h₀τ₂ WalkingParallelPair.zero

/-- The actual original kernel projection commutes with the two earned kernel charts:
\(S.L_0.g\circ e_0=e_K\circ P^\uparrow\).
Source: the original raw projection readout, the native outer-row square, and
cancellation against the chosen native kernel inclusion. -/
theorem coefficientConnectingFirstKernelChartIso_projection :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientConnectingFirstKernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom ≫ S.L₀.g =
      toCommonULiftHom.{uR, uA, uA, max uH (max uA uA')}
        (coefficientConnectingOriginalKernelProjection
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) ≫
      (coefficientConnectingKernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let e₀ := coefficientConnectingFirstKernelChartIso
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let P := toCommonULiftHom.{uR, uA, uA, max uH (max uA uA')}
    (coefficientConnectingOriginalKernelProjection
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
  apply (cancel_mono S.v₀₁.τ₃).1
  calc
    (e₀.hom ≫ S.L₀.g) ≫ S.v₀₁.τ₃ =
        (e₀.hom ≫ S.v₀₁.τ₂) ≫ S.L₁.g := by
      rw [Category.assoc, ← S.v₀₁.comm₂₃, ← Category.assoc]
    _ = (commonULiftKernelComplex.{uR, uA, uA', uH} q₀).f ≫ S.L₁.g := by
      rw [coefficientConnectingFirstKernelChartIso_hom_comp]
    _ = P ≫ coefficientConnectingKernelCoordinate
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl
    _ = (P ≫ eK.hom) ≫ S.v₀₁.τ₃ := by
      rw [Category.assoc, coefficientConnectingKernelChartIso_hom_comp]

variable (σ : A ⧸ f₁.ker →ₗ[R] A ⧸ f₀.ker) (hσ : π₀.comp σ = LinearMap.id)

/-- The entire original kernel-class complex is isomorphic to the actual native
connecting piece \(S.L_0.X_2\to S.L_0.X_3\xrightarrow{\delta}S.L_3.X_1\).
All three component isomorphisms and both map equations were earned; no desired
complex comparison is supplied. Source: native `ShortComplex.isoMk` and the
original kernel projection and connecting-chart characteristics. -/
def coefficientConnectingOriginalKernelClassComplexIso :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    coefficientConnectingOriginalKernelClassComplex.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ ≅ S.L₁' := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let e₀ := coefficientConnectingFirstKernelChartIso
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientConnectingCokernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  refine ShortComplex.isoMk e₀ eK eC.symm
    (coefficientConnectingFirstKernelChartIso_projection
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) ?_
  have h := congrArg (fun f => f ≫ eC.inv)
    (coefficientConnectingRawClass_eq_nativeδ_isomorphicCharts
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)
  simpa only [Category.assoc, Iso.hom_inv_id, comp_id] using h

end LinearMap
