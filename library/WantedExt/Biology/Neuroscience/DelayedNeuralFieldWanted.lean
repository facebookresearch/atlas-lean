/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Normed.Operator.DomainSpectrum
public import MathlibExt.Analysis.ODE.DelayInstability
public import MathlibExt.Analysis.PDE.SemilinearFlow.Interface
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Characteristic values and linear stability of delayed neural fields

A neural field with propagation delays, linearized at a stationary state, generates a strongly
continuous semigroup on the space of histories `C([-τ_m, 0], E)`, whose generator is the
derivative on the histories that satisfy the equation at `0`. The spectrum of that generator is
the spectrum of the leak term together with the characteristic values, the `λ` at which
`Δ(λ) = λ + L₀ - J(λ)` is not injective, where `J(λ) x = L (θ ↦ e^{λθ} x)`; only finitely many
characteristic values lie to the right of the leak spectrum by a margin; and strict negativity of
the real parts of the point spectrum characterises decay for the linearized equation and suffices
for stability and local attraction of the stationary state of the nonlinear one.

The space of histories is complex while the repository's `IsC0Semigroup`, `HasGeneratorAt` and
`generatorDomain` are stated over `ℝ`; they are used here through `restrictScalars ℝ`, which
leaves the orbits and the limit unchanged, so the generator is the same function. The spectra
of the generator are those of `MathlibExt.Analysis.DomainSpectrum`, whose essential spectrum
follows the Fredholm convention; the source uses Kato's semi-Fredholm convention (its
Definition A.7), which can give a smaller set.

## Source

R. Veltz and O. Faugeras, "Stability of the stationary solutions of neural field equations with
propagation delays", *Journal of Mathematical Neuroscience* 1 (2011), 1,
doi:10.1186/2190-8567-1-1: Section 2 (the model, Eq. (1) and the sigmoid of Eq. (2)),
Section 3.1.1 (the semigroup, its generator and Definition 3.2), Lemma 3.3, Proposition 3.4,
Lemma 3.6 and Corollaries 3.5, 3.7 and 3.8. The form of the generator of a delay equation is
the standard one, as in K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear
Evolution Equations*, Springer 2000, Section VI.6.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Topology NNReal

namespace WantedExt.Biology.Neuroscience.DelayedNeuralFieldWanted

open MathlibExt.Analysis.DomainSpectrum MathlibExt.Analysis.PDE.SemilinearFlow
open MathlibExt.Analysis.ODE.DelayInstability (expSegment)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A history of the field: a continuous function from `[-τ_m, 0]` to the space of fields. -/
abbrev History (τm : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Type _ :=
  C(Icc (-τm) (0 : ℝ), E)

/-- `φ'` is the derivative of the history `φ` on `[-τ_m, 0]`: both are restrictions of functions
on the line, the second being the derivative of the first within the interval. -/
def IsHistoryDerivative (τm : ℝ) (φ φ' : History τm E) : Prop :=
  ∃ ψ ψ' : ℝ → E, (∀ θ : Icc (-τm) (0 : ℝ), φ θ = ψ θ ∧ φ' θ = ψ' θ) ∧
    ∀ θ ∈ Icc (-τm) (0 : ℝ), HasDerivWithinAt ψ (ψ' θ) (Icc (-τm) (0 : ℝ)) θ

/-- The data of a delayed neural field linearized at a stationary state: the leak rates and
operator, the maximal delay, the delayed connectivity on histories and its values `J(λ)`, the
generator with its domain and the semigroup it generates, and the stationary state with the
semiflow of the nonlinear equation. -/
structure LinearizedField (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- The number of populations. -/
  p : ℕ
  /-- The leak rates, all positive. -/
  l : Fin p → ℝ
  /-- The maximal propagation delay. -/
  τm : ℝ
  /-- The leak operator on fields. -/
  L₀ : E →L[ℂ] E
  /-- The delayed connectivity, acting on a history. -/
  L : History τm E →L[ℂ] E
  /-- Its value at `λ`, acting on fields. -/
  J : ℂ → E →L[ℂ] E
  /-- The domain of the generator. -/
  D : Submodule ℂ (History τm E)
  /-- The generator of the linearized semigroup. -/
  A : History τm E →ₗ[ℂ] History τm E
  /-- The semigroup of the linearized equation. -/
  T : ℝ≥0 → History τm E →L[ℂ] History τm E
  /-- The stationary state of the nonlinear equation, as a history. -/
  Vf : History τm E
  /-- The semiflow of the nonlinear equation. -/
  Φ : ℝ≥0 → History τm E → History τm E

namespace LinearizedField

variable (F : LinearizedField E)

/-- The characteristic operator `Δ(λ) = λ + L₀ - J(λ)`. -/
noncomputable def charOp (lam : ℂ) : E →L[ℂ] E :=
  lam • (1 : E →L[ℂ] E) + F.L₀ - F.J lam

/-- The characteristic values: the `λ` at which the characteristic operator is not injective. -/
def charValues : Set ℂ := {lam | ¬ Function.Injective (F.charOp lam)}

/-- The semigroup read over the reals, as the repository's `IsC0Semigroup` expects. -/
noncomputable def realT : ℝ≥0 → History F.τm E →L[ℝ] History F.τm E :=
  fun t => (F.T t).restrictScalars ℝ

end LinearizedField

/-- The hypotheses of the model: positive leak rates and maximal delay, the leak spectrum, the
delayed connectivity read at `λ` on the histories `θ ↦ e^{λθ} x` (`expSegment`) with compact and
holomorphic values, the generator as the derivative on the histories that satisfy the equation at
`0`, the semigroup it generates, and the semiflow of the nonlinear equation, stationary at `V_f`,
whose linearization there is the semigroup.

Each leak rate is an eigenvalue of infinite multiplicity, as it is for the field equation of
the source, where `E = L²(Ω, ℝ^p)` and `L₀` acts pointwise: without that, the first two parts of
the theorem below need not hold. For `E = ℂ`, `L₀ = 1` and `L φ = φ(0)` one has `Δ(λ) = λ`, so the
spectrum of the generator is `{0}`, while that of `-L₀` is `{-1}`.

The remainder of the linearization is small uniformly over bounded times, which follows from
the variation-of-constants formula of the source's proof of Corollary 3.8, where it is not
stated; the semiflow is otherwise free data here, and a remainder small only at each fixed
time would not support the nonlinear conclusion. -/
structure LinearizedField.Valid (F : LinearizedField E) : Prop where
  leak_pos : ∀ i, 0 < F.l i
  delay_pos : 0 < F.τm
  populations : 0 < F.p
  leak_spectrum : spectrum ℂ (-F.L₀) = (fun i => ((-F.l i : ℝ) : ℂ)) '' univ
  leak_infinite : ∀ i, ¬ FiniteDimensional ℂ
    (LinearMap.ker ((F.L₀ - (F.l i : ℂ) • (1 : E →L[ℂ] E)) : E →L[ℂ] E).toLinearMap)
  delayed : ∀ lam : ℂ, ∀ x : E, F.J lam x = F.L (expSegment F.τm lam x)
  compact : ∀ lam : ℂ, IsCompactOperator (F.J lam)
  analytic : ∀ x : E, AnalyticOn ℂ (fun lam => F.J lam x) univ
  domain : ∀ φ : History F.τm E, φ ∈ F.D ↔ ∃ φ' : History F.τm E,
    IsHistoryDerivative F.τm φ φ' ∧
      ∀ z : Icc (-F.τm) (0 : ℝ), (z : ℝ) = 0 → φ' z = -F.L₀ (φ z) + F.L φ
  action : ∀ φ ∈ F.D, IsHistoryDerivative F.τm φ (F.A φ)
  semigroup : IsC0Semigroup F.realT
  generator_domain : ∀ φ : History F.τm E, φ ∈ F.D ↔ ∃ y, HasGeneratorAt F.realT φ y
  generator_apply : ∀ φ ∈ F.D, HasGeneratorAt F.realT φ (F.A φ)
  flow_zero : F.Φ 0 = id
  flow_add : ∀ s t : ℝ≥0, F.Φ (s + t) = F.Φ s ∘ F.Φ t
  stationary : ∀ t : ℝ≥0, F.Φ t F.Vf = F.Vf
  linearization : ∀ t₀ : ℝ≥0, ∀ ε > 0, ∃ δ > 0, ∀ t ≤ t₀, ∀ φ : History F.τm E,
    ‖φ‖ < δ → ‖F.Φ t (F.Vf + φ) - F.Vf - F.T t φ‖ ≤ ε * ‖φ‖

/-- **The spectrum of the generator of a delayed neural field** (Proposition 3.4 and
Corollaries 3.5 and 3.7 of the source).

For a linearized delayed neural field satisfying the hypotheses above:

1. the essential spectrum of the generator is the spectrum of `-L₀`, that is `{-l₁, …, -l_p}`;
2. the spectrum of the generator is at most countable and is that set together with the
   characteristic values, and every characteristic value outside it is an isolated point of
   the spectrum and an eigenvalue whose eigenspace is finite dimensional;
3. for every `ε > 0` only finitely many characteristic values have real part at least
   `-min_i l_i + ε`.

The statement gives the eigenspace, the kernel of `λ - A` on the domain; the source's
Proposition 3.4(4) also states that the generalized eigenspace is finite dimensional.

The source states part 3 for the open half-plane `ℜλ > -min_i l_i` (Corollary 3.5), which does
not hold there, as the page records; the margin form is the corrected one and is not proved by
the source.

Source: Veltz and Faugeras, J. Math. Neurosci. 1 (2011) 1, Definition 3.2, Lemma 3.3,
Proposition 3.4 and Corollaries 3.5 and 3.7. -/
theorem_wanted delayed_neural_field_spectrum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : LinearizedField E) (hF : F.Valid) :
    essentialSpectrumOf F.D F.A = spectrum ℂ (-F.L₀) ∧
      (spectrumOf F.D F.A).Countable ∧
      spectrumOf F.D F.A = spectrum ℂ (-F.L₀) ∪ F.charValues ∧
      (∀ lam ∈ F.charValues \ spectrum ℂ (-F.L₀),
        lam ∈ pointSpectrumOf F.D F.A ∧
          (∃ U ∈ 𝓝 lam, U ∩ spectrumOf F.D F.A = {lam}) ∧
          FiniteDimensional ℂ (LinearMap.ker (shiftOnDomain F.D F.A lam))) ∧
      ∀ ε > 0, {lam ∈ F.charValues | -(⨅ i, F.l i) + ε ≤ lam.re}.Finite

/-- **Stability of a stationary state of a delayed neural field** (Lemma 3.6 and Corollary 3.8
of the source). The semigroup of the linearized equation is norm continuous after the maximal
delay; the zero solution of the linearized equation is asymptotically stable exactly when every
point of the point spectrum of the generator has negative real part; and in that case the
stationary state of the nonlinear equation is stable and attracts a neighbourhood of itself.

The source states the criterion as `max ℜ Σ_p(𝒜) < 0`, which presumes a maximum that need not
exist; the condition on every point of the point spectrum is the form used here. The nonlinear
part is stated for any semiflow satisfying the uniform linearization of `Valid`; in that form
it follows from the exponential stability of `T` by a contraction on a time step, and is
posed here, the source proving Corollary 3.8 for its own equation (3) through the
variation-of-constants formula.

Source: Veltz and Faugeras, J. Math. Neurosci. 1 (2011) 1, Lemma 3.6 and Corollary 3.8. -/
theorem_wanted delayed_neural_field_stability
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : LinearizedField E) (hF : F.Valid) :
    (∀ t : ℝ≥0, F.τm < t → ContinuousAt F.T t) ∧
      ((∀ φ : History F.τm E, Tendsto (fun t : ℝ≥0 => F.T t φ) atTop (𝓝 0)) ↔
        ∀ lam ∈ pointSpectrumOf F.D F.A, lam.re < 0) ∧
      ((∀ lam ∈ pointSpectrumOf F.D F.A, lam.re < 0) →
        (∀ ε > 0, ∃ δ > 0, ∀ φ : History F.τm E, ‖φ‖ < δ → ∀ t : ℝ≥0,
            ‖F.Φ t (F.Vf + φ) - F.Vf‖ < ε) ∧
          ∃ δ > 0, ∀ φ : History F.τm E, ‖φ‖ < δ →
            Tendsto (fun t : ℝ≥0 => F.Φ t (F.Vf + φ)) atTop (𝓝 F.Vf))

end WantedExt.Biology.Neuroscience.DelayedNeuralFieldWanted
