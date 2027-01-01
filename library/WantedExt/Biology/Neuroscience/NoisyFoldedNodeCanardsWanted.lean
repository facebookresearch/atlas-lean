/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Stopping

/-!
# Noise near the weak canard of a folded node

This module states covariance growth and local early stochastic escape for the explicit weak
canard of the blown-up folded-node normal form. It does not state the source's concentration
result for covariance tubes. It also does not state an exact noisy-SAO overlap threshold: the
cited source derives only an asymptotic scale there, from estimates with unspecified
multiplicative constants.

## References

* [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
  (Theorems 6.1 and 6.4, Appendices B and D)][berglund2010hunting]
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.Neuroscience.NoisyFoldedNodeCanardsWanted

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "CovarianceMatrix" => Matrix (Fin 2) (Fin 2) ℝ

/-- **Weak primary canard.** The explicit reference path
`(x, y) = (-z, z² - μ / 2)`.

Source: [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
(§6.4)][berglund2010hunting]. -/
def weakCanard (μ z : ℝ) : Plane :=
  WithLp.toLp 2 ![-z, z ^ 2 - μ / 2]

/-- **Linearized drift matrix.** The matrix `A(x)` of the linearized deviation equation in
`z`-time.

Source: [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
(equation (6.6))][berglund2010hunting]. -/
def driftMatrix (μ x : ℝ) : CovarianceMatrix :=
  !![-4 * x, 2; -2 * (μ + 1), 0]

/-- **Normalized diffusion matrix.** The matrix `F⁰`, with slow-to-fast noise ratio `ρ`.

Source: [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
(equation (6.6))][berglund2010hunting]. -/
def diffusionMatrix (ρ : ℝ) : CovarianceMatrix :=
  !![Real.sqrt 2, 0; 0, Real.sqrt 2 * ρ]

/-- **Covariance equation.** The right-hand side of
`μ V' = A(x) V + V A(x)ᵀ + F⁰(F⁰)ᵀ`.

Source: [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
(equation (6.8))][berglund2010hunting]. -/
def covarianceRhs (μ ρ x : ℝ) (V : CovarianceMatrix) : CovarianceMatrix :=
  driftMatrix μ x * V + V * (driftMatrix μ x).transpose +
    diffusionMatrix ρ * (diffusionMatrix ρ).transpose

/-- **Covariance-ODE solution.** At every point of the closed interval `[z₀, z₁]` each entry of
`V` has a two-sided derivative, equal to the entry of `covarianceRhs` at the first coordinate of
`q` divided by `μ`. For `μ ≠ 0` this is the covariance equation; at `μ = 0` it only says that the
derivatives are zero.

Source: [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
(equation (6.8))][berglund2010hunting]. -/
def IsCovarianceSolution (μ ρ z₀ z₁ : ℝ) (q : ℝ → Plane)
    (V : ℝ → CovarianceMatrix) : Prop :=
  ∀ z ∈ Set.Icc z₀ z₁, ∀ i j,
    HasDerivAt (fun u ↦ V u i j) (covarianceRhs μ ρ (q z 0) (V z) i j / μ) z

/-- **Maximal weak-canard deviation.** For `μ > 0` and independent standard Brownian drivers `w`
relative to `F` under `P`, this describes a solution of the nonlinear deviation SDE from the
explicit weak canard; that `w` is such a driver is a hypothesis of the results below, not part of
this definition. For `μ ≤ 0`, only the totalized formulas below are meant. The integral form uses
shifted `z`-time, with `t = 0` corresponding to `z = z₀`. The stopping time `τ` is its maximal
lifetime: almost surely it is strictly positive, the identities and path continuity hold before
`τ`, and the norm tends to infinity as a finite lifetime is approached from below.

The maximal lifetime and its blow-up clause are added here: the source assumes global strong
solutions (§5), which the quadratic drift of (6.5) does not have, and states its results up to
first-exit times.

Source: [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
(§6.4 and equation (6.5))][berglund2010hunting]. -/
def IsWeakCanardDeviation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (w : Fin 2 → ℝ≥0 → Ω → ℝ) (μ σ ρ z₀ : ℝ)
    (τ : Ω → WithTop ℝ≥0) (ζ : ℝ≥0 → Ω → Plane) : Prop :=
  IsStoppingTime F τ ∧ Measurable (Function.uncurry ζ) ∧ StronglyAdapted F ζ ∧
  (∀ᵐ ω ∂P, 0 < τ ω ∧
    ContinuousOn (fun t ↦ ζ t ω) {t | (t : WithTop ℝ≥0) < τ ω}) ∧
  (∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < τ ω →
    ζ T ω 0 = ζ 0 ω 0 +
      (∫ t in Set.Ioc (0 : ℝ) T,
        2 / μ * (ζ t.toNNReal ω 1 - (ζ t.toNNReal ω 0) ^ 2 -
          2 * weakCanard μ (z₀ + t) 0 * ζ t.toNNReal ω 0)) +
      σ * Real.sqrt (2 / μ) * (w 0 T ω - w 0 0 ω) ∧
    ζ T ω 1 = ζ 0 ω 1 +
      (∫ t in Set.Ioc (0 : ℝ) T,
        -2 / μ * (μ + 1) * ζ t.toNNReal ω 0) +
      ρ * σ * Real.sqrt (2 / μ) * (w 1 T ω - w 1 0 ω)) ∧
  ∀ᵐ ω ∂P, ∀ T : ℝ≥0, τ ω = T →
    Tendsto (fun t ↦ ‖ζ t ω‖) (𝓝[<] T) atTop

/-- **Early-escape tube event.** The event that a maximal deviation remains alive and satisfies
`‖ζ‖² < η² z'` at every coordinate `z' ≥ z₀` from `√μ` through `z`.

Source: [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
(equation (6.18))][berglund2010hunting]. -/
def staysInEarlyEscapeTube {Ω : Type*} (z₀ μ η z : ℝ)
    (τ : Ω → WithTop ℝ≥0) (ζ : ℝ≥0 → Ω → Plane) : Set Ω :=
  {ω | ∀ t : ℝ≥0, Real.sqrt μ ≤ z₀ + t → z₀ + t ≤ z →
    (t : WithTop ℝ≥0) < τ ω ∧ ‖ζ t ω‖ ^ 2 < η ^ 2 * (z₀ + t)}

/-- **Covariance growth along the weak primary canard.** Fix `-1 < z₀ < 0` and a noise ratio
`ρ > 0`. Let `V` solve the covariance equation
`μ V' = A(-z) V + V A(-z)ᵀ + F⁰(F⁰)ᵀ` along the weak canard on `[z₀, √μ]`, with
`V(z₀) = 0`. There are positive constants depending on `z₀` and `ρ` such that, uniformly for
small positive `μ`, both diagonal covariance entries grow like `1 / |z|` on
`z₀ + K μ |log μ| ≤ z ≤ -√μ` and like `1 / √μ` on `|z| ≤ √μ`. The off-diagonal entries and
the difference of the diagonal entries remain bounded on `z₀ ≤ z ≤ √μ`. The deterministic
reference path is the explicit weak canard, so no generic maximal-canard hypothesis is used.

Source: [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
(Theorem 6.1, (6.8)–(6.11), and Appendix B)][berglund2010hunting]. -/
public theorem_wanted covariance_growth_along_weak_canard
    (z₀ ρ : ℝ) (V : ℝ → ℝ → CovarianceMatrix)
    (hz₀ : -1 < z₀ ∧ z₀ < 0) (hρ : 0 < ρ)
    (hV : ∀ μ, 0 < μ → μ < 1 →
      IsCovarianceSolution μ ρ z₀ (Real.sqrt μ) (weakCanard μ) (V μ))
    (hV₀ : ∀ μ, 0 < μ → μ < 1 → V μ z₀ = 0) :
    ∃ cminus cplus K μ₀ : ℝ,
      0 < cminus ∧ cminus < cplus ∧ 0 < K ∧ 0 < μ₀ ∧ μ₀ < 1 ∧
      ∀ μ, 0 < μ → μ < μ₀ →
        (∀ z ∈ Set.Icc (z₀ + K * μ * |Real.log μ|) (-Real.sqrt μ),
          cminus / |z| ≤ V μ z 0 0 ∧ V μ z 0 0 ≤ cplus / |z| ∧
          cminus / |z| ≤ V μ z 1 1 ∧ V μ z 1 1 ≤ cplus / |z|) ∧
        (∀ z ∈ Set.Icc (-Real.sqrt μ) (Real.sqrt μ),
          cminus / Real.sqrt μ ≤ V μ z 0 0 ∧
            V μ z 0 0 ≤ cplus / Real.sqrt μ ∧
          cminus / Real.sqrt μ ≤ V μ z 1 1 ∧
            V μ z 1 1 ≤ cplus / Real.sqrt μ) ∧
        ∀ z ∈ Set.Icc z₀ (Real.sqrt μ),
          |V μ z 0 1| ≤ cplus ∧ |V μ z 1 0| ≤ cplus ∧
            |V μ z 1 1 - V μ z 0 0| ≤ cplus

/-- **Local early escape from the weak primary canard.** Fix `ρ > 0`, and let the driving
coordinates be two independent standard `F`-Brownian motions, with `z`-time intensities
`σ √(2 / μ)` and `ρ σ √(2 / μ)`. For every sufficiently small tube factor `η > 0`, constants
`κ`, `C₀`, `γ₁`, `γ₂`, `μ₀`, and `σ₀` are then chosen.
For `0 < μ < μ₀`, `0 < σ < σ₀`, and `z > √μ`, if
`σ |log σ|^γ₁ ≤ μ^(3/4)`, then a maximal deviation started at zero on the weak canard at
`z = √μ` stays alive and in the tube `‖ζ‖² < η² z'` for all `√μ ≤ z' ≤ z` with probability
at most `C₀ |log σ|^γ₂ exp (-κ (z² - μ) / (μ |log σ|))`.

The existential upper bound on `η` records the small-neighbourhood choice in (D.41)–(D.42).
The process starts at `z = √μ` inside the small set used in Lemma D.5 and (D.56)–(D.61), as the
proof does. The source does not prove this estimate for a path started on the weak canard at
`z₀ < 0`; that extension would additionally require Proposition D.4.

Source: [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
(Theorem 6.4, (6.18)–(6.20), Lemma D.5, and Appendix D)][berglund2010hunting]. -/
public theorem_wanted early_escape_from_weak_canard
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (ρ : ℝ)
    (w : ℝ → ℝ → Fin 2 → ℝ≥0 → Ω → ℝ)
    (τ : ℝ → ℝ → Ω → WithTop ℝ≥0)
    (ζ : ℝ → ℝ → ℝ≥0 → Ω → Plane)
    (hρ : 0 < ρ)
    (hw : ∀ μ σ i, 0 < μ → μ < 1 → 0 < σ → IsBrownianReal (w μ σ i) P)
    (hwAdapted : ∀ μ σ i, 0 < μ → μ < 1 → 0 < σ → Adapted F (w μ σ i))
    (hwIndep : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      iIndepFun (fun i ω ↦ fun t ↦ w μ σ i t ω) P)
    (hwIncrements : ∀ μ σ s t, 0 < μ → μ < 1 → 0 < σ → s ≤ t →
      Indep (F s) (MeasurableSpace.comap
        (fun ω ↦ fun i ↦ w μ σ i t ω - w μ σ i s ω) inferInstance) P)
    (hζ : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      IsWeakCanardDeviation P F (w μ σ) μ σ ρ (Real.sqrt μ) (τ μ σ) (ζ μ σ))
    (hζ₀ : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      ∀ᵐ ω ∂P, ζ μ σ 0 ω = 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η, 0 < η → η < η₀ →
        ∃ κ C₀ γ₁ γ₂ μ₀ σ₀ : ℝ,
          0 < κ ∧ 0 < C₀ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ 0 < μ₀ ∧ μ₀ < 1 ∧
          0 < σ₀ ∧ σ₀ < 1 ∧
          ∀ μ σ z, 0 < μ → μ < μ₀ → 0 < σ → σ < σ₀ → Real.sqrt μ < z →
            σ * |Real.log σ| ^ γ₁ ≤ Real.rpow μ (3 / 4 : ℝ) →
            P (staysInEarlyEscapeTube (Real.sqrt μ) μ η z (τ μ σ) (ζ μ σ)) ≤
              ENNReal.ofReal (C₀ * |Real.log σ| ^ γ₂ *
                Real.exp (-κ * (z ^ 2 - μ) / (μ * |Real.log σ|)))

end WantedExt.Biology.Neuroscience.NoisyFoldedNodeCanardsWanted
