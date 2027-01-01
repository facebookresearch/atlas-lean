/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Beta

/-! # Beta equilibrium of the Fokker–Planck opinion model -/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.OpinionFokkerPlanckWanted

open Filter MeasureTheory ProbabilityTheory Set Topology

/-- **Stationary opinions under uniform compromise and bounded self-thinking.**
The ATLAS page attributes the following equilibrium to Zanella. Let the compromise rate
`λ ∈ (0, 1)`, the noise variance `σ² > 0` and the mean opinion `m ∈ (-1, 1)`. Write
`ν = σ² / λ`, `a = (1 + m) / ν` and `b = (1 - m) / ν`. For `D(w) = √(1 - w²)` the flux is
`J[g](w) = λ (w - m) g(w) + (σ² / 2) (D² g)'(w)`.

On `(-1, 1)` the density `f(w) = betaPDFReal a b ((1 + w) / 2) / 2` is
`(1 + w)^(a - 1) (1 - w)^(b - 1) / (2^(2 / ν - 1) B(a, b))` and has zero flux throughout.
It is the unique differentiable nonnegative density on this open interval with mass one,
mean `m`, stationary equation `J[f]' = 0` and flux tending to zero at both endpoints from
inside. Its second moment is `ν / (2 + ν) + 2 m² / (2 + ν)`.

For `m = 0` and `ν < 1`, the density strictly increases up to zero and strictly decreases
afterwards. For `m = 0` and `ν > 1`, it strictly decreases up to zero and strictly increases
afterwards, tending to infinity at both ends.

Source: [M. Zanella, *Kinetic models for epidemic dynamics in the presence of opinion
polarization* (§2.2, equations (11)–(13)) (not read; unverified)][zanella2023polarization]. -/
theorem_wanted beta_noFluxEquilibrium {lam σsq m : ℝ} (hlam : lam ∈ Ioo 0 1)
    (hσsq : 0 < σsq) (hm : m ∈ Ioo (-1) 1) :
    let I := Ioo (-1 : ℝ) 1
    let ν := σsq / lam
    let a := (1 + m) / ν
    let b := (1 - m) / ν
    let f (w : ℝ) := betaPDFReal a b ((1 + w) / 2) / 2
    let D (w : ℝ) := Real.sqrt (1 - w ^ 2)
    let J (g : ℝ → ℝ) (w : ℝ) :=
      lam * (w - m) * g w + σsq / 2 * deriv (fun u => D u ^ 2 * g u) w
    let stationary (g : ℝ → ℝ) :=
      DifferentiableOn ℝ g I ∧ (∀ w ∈ I, 0 ≤ g w) ∧
      (∫ w in I, g w) = 1 ∧ (∫ w in I, w * g w) = m ∧
      (∀ w ∈ I, HasDerivAt (J g) 0 w) ∧
      Tendsto (J g) (𝓝[>] (-1)) (𝓝 0) ∧ Tendsto (J g) (𝓝[<] 1) (𝓝 0)
    (∀ w ∈ I, f w = (1 + w) ^ (a - 1) * (1 - w) ^ (b - 1) /
      ((2 : ℝ) ^ (2 / ν - 1) * beta a b) ∧ J f w = 0) ∧
    stationary f ∧ (∀ g, stationary g → EqOn g f I) ∧
    (∫ w in I, w ^ 2 * f w) = ν / (2 + ν) + 2 / (2 + ν) * m ^ 2 ∧
    (m = 0 → ν < 1 → StrictMonoOn f (Ioc (-1) 0) ∧ StrictAntiOn f (Ico 0 1)) ∧
    (m = 0 → 1 < ν → StrictAntiOn f (Ioc (-1) 0) ∧ StrictMonoOn f (Ico 0 1) ∧
      Tendsto f (𝓝[>] (-1)) atTop ∧ Tendsto f (𝓝[<] 1) atTop)

end WantedExt.Biology.Epidemiology.OpinionFokkerPlanckWanted
