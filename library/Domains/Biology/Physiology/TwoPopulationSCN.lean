/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-population phase model of the suprachiasmatic nucleus

The finite-population sine drifts of the ventral (light-sensing) and dorsal clusters, the
light-sensing fraction, the cluster order parameters, and the two-population phase model itself,
given as the predicate on phase paths that its defining conditions characterize.
-/

@[expose] public section

namespace WantedExt.Biology.TwoPopulationSCNWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The drift of the two-population phase model without light pulses. For natural frequencies `ω`
and phases `θ`, the drift of ventral neuron `k` (`Sum.inl k`) is
`ω (inl k) + (Kvv / Mv) ∑ⱼ sin (θ (inl j) - θ (inl k)) + (Kdv / Md) ∑ⱼ sin (θ (inr j) - θ (inl k))`,
and that of dorsal neuron `k` (`Sum.inr k`) is
`ω (inr k) + (Kdd / Md) ∑ⱼ sin (θ (inr j) - θ (inr k)) + (Kvd / Mv) ∑ⱼ sin (θ (inl j) - θ (inr k))`.
The sizes `Mv`, `Md` are positive integers and the couplings are real; the subscripts of a coupling
name its source cluster, then its destination, and each sum runs over every neuron of the source
cluster. -/
noncomputable def phaseDrift (Mv Md : ℕ+) (Kvv Kdv Kdd Kvd : ℝ)
    (ω θ : Fin (Mv : ℕ) ⊕ Fin (Md : ℕ) → ℝ) :
    Fin (Mv : ℕ) ⊕ Fin (Md : ℕ) → ℝ
  | .inl k => ω (.inl k) + Kvv / (Mv : ℝ) *
      (∑ j : Fin (Mv : ℕ), Real.sin (θ (.inl j) - θ (.inl k))) +
      Kdv / (Md : ℝ) *
      (∑ j : Fin (Md : ℕ), Real.sin (θ (.inr j) - θ (.inl k)))
  | .inr k => ω (.inr k) + Kdd / (Md : ℝ) *
      (∑ j : Fin (Md : ℕ), Real.sin (θ (.inr j) - θ (.inr k))) +
      Kvd / (Mv : ℝ) *
      (∑ j : Fin (Mv : ℕ), Real.sin (θ (.inl j) - θ (.inr k)))

/-- The fraction of neurons in the light-sensing ventral population. -/
noncomputable def lightFraction (Mv Md : ℕ+) : ℝ :=
  (Mv : ℝ) / ((Mv : ℝ) + (Md : ℝ))

/-- The complex Kuramoto order parameter of a finite nonempty population. -/
noncomputable def orderParameter (M : ℕ+) (θ : Fin (M : ℕ) → ℝ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ j, Complex.exp ((θ j : ℂ) * Complex.I)

/-- The synchrony of a finite nonempty population of phases `θ`: the modulus `‖Z‖` of its complex
Kuramoto order parameter `Z = (1/M) ∑ⱼ exp(i θⱼ)`. -/
noncomputable def synchrony (M : ℕ+) (θ : Fin (M : ℕ) → ℝ) : ℝ :=
  ‖orderParameter M θ‖

/-- The principal mean phase, present only for positive synchrony. -/
noncomputable def meanPhase (M : ℕ+) (θ : Fin (M : ℕ) → ℝ) : Option ℝ :=
  if 0 < synchrony M θ then some (Complex.arg (orderParameter M θ)) else none

/-- The predicate on the phases `θ` of a finite nonempty population that its synchrony `R` lies in
`[0,1]`, that its mean phase is absent exactly when `R = 0`, and that, for every real `ψ`, its mean
phase is `ψ` exactly when `R > 0`, `ψ` is the principal argument of its complex Kuramoto order
parameter `Z`, and `Z = R exp(i ψ)`. -/
def OrderParameterSpec (M : ℕ+) (θ : Fin (M : ℕ) → ℝ) : Prop :=
  synchrony M θ ∈ Set.Icc (0 : ℝ) 1 ∧
    (meanPhase M θ = none ↔ synchrony M θ = 0) ∧
    ∀ ψ : ℝ, meanPhase M θ = some ψ ↔
      0 < synchrony M θ ∧ ψ = Complex.arg (orderParameter M θ) ∧
        orderParameter M θ = (synchrony M θ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)

/-- **Two-population phase model of the suprachiasmatic nucleus, without light pulses.**
The wanted predicate on phase paths is characterized by the two finite-population sine drifts,
independent white-noise driving, Cauchy natural-frequency laws, the light-sensing fraction, and
the cluster order parameters. `Sum.inl` indexes the light-sensing ventral neurons; `Sum.inr`
indexes the dorsal neurons, which do not receive light. Population sizes are positive integers.
Couplings are arbitrary real numbers, normalized by the source population size, including every
source neuron in each sum. `D` is nonnegative and the common Cauchy scale `γ` is strictly positive.
The locations `ω₀v, ω₀d` are medians, called mean frequencies in the source; no finite expectation
of a Cauchy variable is asserted, and no independence of the natural frequencies is required.

White noise is interpreted rigorously as the distributional derivative of `√2 B`, where each
`B k` is a standard Brownian motion and the whole family is independent across both populations.
Thus its mean is zero and its covariance is `2 δₖₗ δ(t-s)`. The phase equations are the additive
integral equations with driving increments `√D √2 (B k t - B k 0)`. Almost-sure path continuity
and measurable time evaluations supply the regularity for this stochastic interpretation;
continuity makes the finite drift sums integrable on every bounded time interval. Real phases
are lifts of angles, and the principal mean phase is defined only at positive synchrony.

Source: K. M. Hannay, D. B. Forger and V. Booth, "Seasonality and light phase-resetting in the
mammalian circadian rhythm", Scientific Reports 10 (2020), 19506,
https://doi.org/10.1038/s41598-020-74002-2, Results, "Formulation of the model", Eqs. (1a)–(2),
and "Macroscopic model", Eq. (3). This definition does not assert the macroscopic reduction. -/
def two_population_phase_model (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Mv Md : ℕ+)
    (Kvv Kdv Kdd Kvd ω₀v ω₀d : ℝ) (D γ : ℝ≥0)
    (ω : Fin (Mv : ℕ) ⊕ Fin (Md : ℕ) → Ω → ℝ)
    (B : Fin (Mv : ℕ) ⊕ Fin (Md : ℕ) → ℝ≥0 → Ω → ℝ) :
    { isModel : (Fin (Mv : ℕ) ⊕ Fin (Md : ℕ) → ℝ≥0 → Ω → ℝ) → Prop //
      ∀ φ, isModel φ ↔
        0 < γ ∧
        (∀ k, IsBrownianReal (B k) P) ∧
        iIndepFun (fun k ξ t => B k t ξ) P ∧
        (∀ k : Fin (Mv : ℕ), HasLaw (ω (.inl k)) (cauchyMeasure ω₀v γ) P) ∧
        (∀ k : Fin (Md : ℕ), HasLaw (ω (.inr k)) (cauchyMeasure ω₀d γ) P) ∧
        (∀ x : ℝ, cauchyPDFReal ω₀v γ x =
          (1 / Real.pi) * (γ : ℝ) / ((x - ω₀v) ^ 2 + (γ : ℝ) ^ 2)) ∧
        (∀ x : ℝ, cauchyPDFReal ω₀d γ x =
          (1 / Real.pi) * (γ : ℝ) / ((x - ω₀d) ^ 2 + (γ : ℝ) ^ 2)) ∧
        lightFraction Mv Md ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ k t, AEMeasurable (φ k t) P) ∧
        (∀ᵐ ξ ∂P, ∀ k, Continuous (fun t => φ k t ξ)) ∧
        (∀ᵐ ξ ∂P, ∀ (t : ℝ≥0) k,
          φ k t ξ = φ k 0 ξ +
            (∫ s in (0 : ℝ)..(t : ℝ),
              phaseDrift Mv Md Kvv Kdv Kdd Kvd (fun j => ω j ξ)
                (fun j => φ j s.toNNReal ξ) k) +
            Real.sqrt (D : ℝ) * Real.sqrt 2 * (B k t ξ - B k 0 ξ)) ∧
        (∀ (t : ℝ≥0) (ξ : Ω),
          OrderParameterSpec Mv (fun j => φ (.inl j) t ξ) ∧
          OrderParameterSpec Md (fun j => φ (.inr j) t ξ)) } :=
  ⟨_, fun _ => Iff.rfl⟩

end WantedExt.Biology.TwoPopulationSCNWanted
