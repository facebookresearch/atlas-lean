/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.InfectionRateFeedback
public import Domains.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos
public import Domains.Biology.Epidemiology.InfectionRateFeedbackStability
public import MathlibExt.Analysis.LaplaceTransform.Basic
public import Domains.Biology.Epidemiology.InfectionRateFeedbackDelayedFeedbackUnstable
public import Domains.Biology.Epidemiology.InfectionRateFeedbackHospitalFeedbackLocallyStable

/-!
# Stability of restriction feedback on infections and hospital occupancy

The models, their equilibria and the characteristic-equation statements are in
`Domains.Biology.Epidemiology.InfectionRateFeedback` or among the existing declarations named in its
overview. `shiftedExpDelay_exists_root_re_pos` is proved in
`Domains.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos`, and
`delayedFeedback_locallyStable` for `γ d < π / 2` is proved in
`Domains.Biology.Epidemiology.InfectionRateFeedbackStability`. This file records the remaining
stability statements for the nonlinear controlled systems of Galante, Ravazzi, Garetto and
Leonardi.

* `delayedFeedback_unstable`: for `γ > 0`, `R₀ > 1`, `σ, λ_C > 0` and `γ d > π / 2`, the
  equilibrium `Ĩ⋆ = R₀ λ_C / σ` of the delayed feedback equation is unstable.
* `IsDistributedFeedbackSolution`: the feedback equation with a distributed delay, whose
  restriction `ρ(t) = max {1, ∫_{τ > 0} 𝔣_d(τ) λ_U(t - τ) dτ / λ_C}` averages the new-infection
  rate over the delay density `𝔣_d`. The Laplace transform of `𝔣_d` is
  `𝔉_d(z) = laplace (fun τ => (𝔣_d τ : ℂ)) z = ∫_{τ > 0} e^{-z τ} 𝔣_d(τ) dτ`; where the integrand
  is not integrable on `(0, ∞)`, the integral, and so `𝔉_d(z)`, is `0`.
* `distributedFeedback_locallyStable`: for `γ > 0`, `R₀ > 1`, `σ, λ_C > 0` and a probability
  density `𝔣_d` on `(0, ∞)` such that every root of `z + γ 𝔉_d(z) = 0` has negative real part,
  `Ĩ⋆` is locally asymptotically stable (Theorem 2).
* `expDelayFeedback_locallyStable`: with the exponential density `δ e^{-δ τ}`, `δ > 0`, `Ĩ⋆` is
  locally asymptotically stable (Corollary 2).
* `shiftedExpDelayFeedback_locallyStable`, `shiftedExpDelayFeedback_unstable`: with the shifted
  exponential density `δ e^{-δ (τ - d)} 𝟙_{τ ≥ d}`, `δ > 0`, `Ĩ⋆` is locally asymptotically
  stable for `0 ≤ d < d⋆` and unstable for `d > d⋆`, where
  `d⋆ = MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ` (Corollary 3). As `δ` grows
  from `0` to `∞`, `d⋆` grows from `1 / γ` to `π / (2 γ)`
  (`MetaMathlibExt.ShiftedExponentialDelay.criticalDelay_strictMonoOn`, `tendsto_criticalDelay_zero`
  and `tendsto_criticalDelay_atTop`).

The hospital-based stability theorem `hospitalFeedback_locallyStable` is proved in
`Domains.Biology.Epidemiology.InfectionRateFeedbackHospitalFeedbackLocallyStable`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted

open Real Set Filter MeasureTheory
open scoped Topology
open Domains.Biology.Epidemiology.InfectionRateFeedback

/-! ### Distributed feedback delay -/

/-- **Solution of the feedback equation with a distributed delay.** For a delay density `𝔣_d`
on `(0, ∞)`, `Ĩ` solves `Ĩ'(t) = γ (R₀ / ρ(t) - 1) Ĩ(t)` with the restriction
`ρ(t) = max {1, ∫_{τ > 0} 𝔣_d(τ) λ_U(t - τ) dτ / λ_C}` for the new-infection rate `λ_U = σ Ĩ`,
that is `ρ(t) = delayedRestriction σ λ_C (∫_{τ > 0} 𝔣_d(τ) Ĩ(t - τ) dτ)`, and history `φ` on
`(-∞, 0]`: `Ĩ = φ` on `(-∞, 0]`, `Ĩ` is continuous, for every `t ≥ 0` the function
`τ ↦ 𝔣_d(τ) Ĩ(t - τ)` is integrable on `(0, ∞)`, and at every `t ≥ 0` the right derivative of `Ĩ`
is `γ (R₀ / ρ(t) - 1) Ĩ(t)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV, Eq. (6), and
Section IV-B, Theorem 2. -/
structure IsDistributedFeedbackSolution (γ R0 σ lamC : ℝ) (f φ I : ℝ → ℝ) : Prop where
  eqOn_history : EqOn I φ (Iic 0)
  continuous : Continuous I
  integrableOn : ∀ t, 0 ≤ t → IntegrableOn (fun τ => f τ * I (t - τ)) (Ioi 0)
  hasDerivWithinAt : ∀ t, 0 ≤ t →
    HasDerivWithinAt I
      (γ * (R0 / delayedRestriction σ lamC (∫ τ in Ioi 0, f τ * I (t - τ)) - 1) * I t) (Ici t) t

/-- **Local asymptotic stability under a distributed feedback delay (Theorem 2).** Let `γ > 0`,
`R₀ > 1`, `σ > 0` and `λ_C > 0`, and let the delay density `𝔣_d` be a probability density on
`(0, ∞)`: nonnegative and integrable there, with integral `1`. Suppose every root `z ∈ ℂ` of
`z + γ 𝔉_d(z) = 0` has negative real part, where `𝔉_d(z) = laplace (fun τ => (𝔣_d τ : ℂ)) z` is
the Laplace transform `∫_{τ > 0} e^{-z τ} 𝔣_d(τ) dτ`, taken to be `0` where the integrand is not
integrable on `(0, ∞)`. Then for every `ε > 0` there is `η > 0` such that every solution `Ĩ` of
the feedback equation with delay density `𝔣_d` whose history stays within `η` of
`Ĩ⋆ = R₀ λ_C / σ` on `(-∞, 0]` stays within `ε` of `Ĩ⋆` and converges to `Ĩ⋆`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 2 and its proof,
Eq. (11). -/
theorem_wanted distributedFeedback_locallyStable {γ R0 σ lamC : ℝ} {f : ℝ → ℝ} (hγ : 0 < γ)
    (hR0 : 1 < R0) (hσ : 0 < σ) (hlam : 0 < lamC) (hf : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ f τ)
    (hfi : IntegrableOn f (Ioi 0)) (hf1 : ∫ τ in Ioi 0, f τ = 1)
    (hroots : ∀ z : ℂ, z + γ * laplace (fun τ => (f τ : ℂ)) z = 0 → z.re < 0) :
    ∀ ε > 0, ∃ η > 0, ∀ φ I : ℝ → ℝ, IsDistributedFeedbackSolution γ R0 σ lamC f φ I →
      (∀ s ∈ Iic (0 : ℝ), |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) →
      (∀ t, |I t - feedbackEquilibrium R0 σ lamC| ≤ ε) ∧
        Tendsto I atTop (𝓝 (feedbackEquilibrium R0 σ lamC))

/-- **Local asymptotic stability under an exponential feedback delay (Corollary 2).** Let
`γ > 0`, `R₀ > 1`, `σ > 0`, `λ_C > 0` and `δ > 0`, and let the delay density be
`𝔣_d(τ) = δ e^{-δ τ}` on `(0, ∞)`. Then for every `ε > 0` there is `η > 0` such that every
solution `Ĩ` of the feedback equation with delay density `𝔣_d` whose history stays within `η` of
`Ĩ⋆ = R₀ λ_C / σ` on `(-∞, 0]` stays within `ε` of `Ĩ⋆` and converges to `Ĩ⋆`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 2, and
Appendix G, Eq. (26). -/
theorem_wanted expDelayFeedback_locallyStable {γ R0 σ lamC δ : ℝ} (hγ : 0 < γ) (hR0 : 1 < R0)
    (hσ : 0 < σ) (hlam : 0 < lamC) (hδ : 0 < δ) :
    ∀ ε > 0, ∃ η > 0, ∀ φ I : ℝ → ℝ,
      IsDistributedFeedbackSolution γ R0 σ lamC (fun τ => δ * exp (-(δ * τ))) φ I →
      (∀ s ∈ Iic (0 : ℝ), |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) →
      (∀ t, |I t - feedbackEquilibrium R0 σ lamC| ≤ ε) ∧
        Tendsto I atTop (𝓝 (feedbackEquilibrium R0 σ lamC))

/-- **Local asymptotic stability under a short shifted exponential feedback delay
(Corollary 3).** Let `γ > 0`, `R₀ > 1`, `σ > 0`, `λ_C > 0` and `δ > 0`, let
`0 ≤ d < d⋆ = MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ`, and let the delay density
be `𝔣_d(τ) = δ e^{-δ (τ - d)}` for `τ ≥ d` and `0` otherwise. Then for every `ε > 0` there is
`η > 0` such that every solution `Ĩ` of the feedback equation with delay density `𝔣_d` whose
history stays within `η` of `Ĩ⋆ = R₀ λ_C / σ` on `(-∞, 0]` stays within `ε` of `Ĩ⋆` and converges
to `Ĩ⋆`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3, and
Appendix G, Eqs. (27)–(29). -/
theorem_wanted shiftedExpDelayFeedback_locallyStable {γ R0 σ lamC δ d : ℝ} (hγ : 0 < γ)
    (hR0 : 1 < R0) (hσ : 0 < σ) (hlam : 0 < lamC) (hδ : 0 < δ) (hd : 0 ≤ d)
    (hdc : d < MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ) :
    ∀ ε > 0, ∃ η > 0, ∀ φ I : ℝ → ℝ,
      IsDistributedFeedbackSolution γ R0 σ lamC
        ((Ici d).indicator fun τ => δ * exp (-(δ * (τ - d)))) φ I →
      (∀ s ∈ Iic (0 : ℝ), |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) →
      (∀ t, |I t - feedbackEquilibrium R0 σ lamC| ≤ ε) ∧
        Tendsto I atTop (𝓝 (feedbackEquilibrium R0 σ lamC))

/-- **Instability under a long shifted exponential feedback delay (Corollary 3).** Let `γ > 0`,
`R₀ > 1`, `σ > 0`, `λ_C > 0` and `δ > 0`, let
`d > d⋆ = MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ`, and let the delay density be
`𝔣_d(τ) = δ e^{-δ (τ - d)}` for `τ ≥ d` and `0` otherwise. There is `ε > 0` such that for every
`η > 0` some solution of the feedback equation with delay density `𝔣_d` has history within `η` of
`Ĩ⋆ = R₀ λ_C / σ` on `(-∞, 0]` and leaves the `ε`-neighbourhood of `Ĩ⋆` at some time `t ≥ 0`. The
boundary case `d = d⋆`, which the source also counts as unstable, is outside this statement.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3, and
Appendix G, Eqs. (27)–(29). -/
theorem_wanted shiftedExpDelayFeedback_unstable {γ R0 σ lamC δ d : ℝ} (hγ : 0 < γ)
    (hR0 : 1 < R0) (hσ : 0 < σ) (hlam : 0 < lamC) (hδ : 0 < δ)
    (hdc : MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ < d) :
    ∃ ε > 0, ∀ η > 0, ∃ φ I : ℝ → ℝ,
      IsDistributedFeedbackSolution γ R0 σ lamC
        ((Ici d).indicator fun τ => δ * exp (-(δ * (τ - d)))) φ I ∧
      (∀ s ∈ Iic (0 : ℝ), |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) ∧
      ∃ t, 0 ≤ t ∧ ε < |I t - feedbackEquilibrium R0 σ lamC|

end WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted
