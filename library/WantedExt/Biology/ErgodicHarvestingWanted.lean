/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.Order.LocalExtr

/-!
# Ergodic harvesting in a random environment

A bounded, adapted rate acts on the per-capita drift of a positive diffusion. The objective
is a pathwise lower limit, not an expected or discounted reward. The three yield regimes
share the same comparison with arbitrary admissible strategies.

## References

* [A. Hening, D. H. Nguyen, S. C. Ungureanu and T. K. Wong, *Asymptotic harvesting of
  populations in random environments* (§§2–3, Appendices A–B)][hening2018harvesting].
-/

@[expose] public section

namespace WantedExt.Biology.ErgodicHarvestingWanted

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **Admissible harvesting and the population equation.** Given a filtration `F` and a
measure `P`, the rate `h` must be adapted to `F` and take values in `[0,M]`. The stock `X`
must also be adapted. With Brownian driver `B` and its natural filtration this is the model
`dX = X (μ(X) - h) dt + σ X dB` in integrated logarithmic form: almost surely `X` is
continuous, starts at `x`, stays positive and satisfies
`log X(t) = log x + ∫₀ᵗ (μ(X(s)) - h(s) - σ²/2) ds + σ (B(t) - B(0))`
for every `t ≥ 0`, with an integrable drift on each such interval. This formulation follows
`WantedExt.Biology.StochasticLotkaVolterraFoodChainWanted.IsFoodChainSolution`.

Source: [A. Hening, D. H. Nguyen, S. C. Ungureanu and T. K. Wong, *Asymptotic harvesting of
populations in random environments* (§2, (2.2)–(2.3), Remark 2.3)][hening2018harvesting]. -/
def IsHarvestSolution (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (μ : ℝ → ℝ) (σ M x : ℝ) (h X : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted F h ∧ (∀ t ω, h t ω ∈ Icc 0 M) ∧ Adapted F X ∧
    ∀ᵐ ω ∂P, Continuous (X · ω) ∧ X 0 ω = x ∧ ∀ t : ℝ≥0,
      let drift := fun s : ℝ ↦ μ (X s.toNNReal ω) - h s.toNNReal ω - σ ^ 2 / 2
      0 < X t ω ∧ IntervalIntegrable drift volume 0 t ∧
        Real.log (X t ω) = Real.log x + (∫ s in (0 : ℝ)..t, drift s) + σ * (B t ω - B 0 ω)

/-- **Asymptotic yield.** For stock `X`, rate `h` and nonnegative instantaneous yield `Φ`,
the yield on path `ω` is `liminf` as real time `T → ∞` of `T⁻¹ ∫₀ᵀ Φ(X(t) h(t)) dt`.
The integral uses the nonnegative part and the lower limit takes values in `[0,∞]`. The
average at `T = 0` is set to zero by the division convention.

Source: [A. Hening, D. H. Nguyen, S. C. Ungureanu and T. K. Wong, *Asymptotic harvesting of
populations in random environments* (§2, (2.5))][hening2018harvesting]. -/
noncomputable def asymptoticYield (Φ : ℝ → ℝ) (h X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  liminf (fun T : ℝ≥0 ↦
    (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (Φ (X t.toNNReal ω * h t.toNNReal ω))) /
      (T : ℝ≥0∞)) atTop

/-- **Optimal stationary Markov harvesting.** For `IsHarvestSolution` with measure `P`,
filtration `F`, driver `B`, growth `μ`, volatility `σ` and cap `M`, let `Φ` be the yield
function. The feedback `v`, extended measurably to all of `ℝ` with values in `[0,M]`, must
attain a finite nonnegative value `ρ` from every `x > 0`. The equation
with `h(t) = v(X(t))` must have a solution, and every such solution must give asymptotic
yield `ρ` almost surely. For each admissible rate and corresponding stock the asymptotic
yield is at most `ρ` almost surely. The exceptional set may depend on the competitor.

Source: [A. Hening, D. H. Nguyen, S. C. Ungureanu and T. K. Wong, *Asymptotic harvesting of
populations in random environments* (§2, (2.3)–(2.5), Remark 2.3; Appendix A, (A.3)–(A.4),
Theorem A.1)][hening2018harvesting]. -/
def IsOptimalFeedback (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (μ : ℝ → ℝ) (σ M : ℝ) (Φ v : ℝ → ℝ) (ρ : ℝ≥0) : Prop :=
  Measurable v ∧ (∀ y, v y ∈ Icc 0 M) ∧ ∀ x : ℝ, 0 < x →
    let solves := IsHarvestSolution P F B μ σ M x
    let feedback := fun (X : ℝ≥0 → Ω → ℝ) t ω ↦ v (X t ω)
    (∃ X, solves (feedback X) X) ∧
    (∀ X, solves (feedback X) X → ∀ᵐ ω ∂P, asymptoticYield Φ (feedback X) X ω = ρ) ∧
    ∀ h X, solves h X → ∀ᵐ ω ∂P, asymptoticYield Φ h X ω ≤ ρ

/-- **Bang-bang and continuous optimal ergodic harvesting.** Let `B` be a standard Brownian
motion under `P` with measurable coordinates. Take `σ, M > 0` and a locally Lipschitz,
nonincreasing per-capita growth function `μ` on `[0,∞)` tending to `-∞`, with a unique
maximizer of `y μ(y)` there. Suppose `μ(0) - σ²/2 > 0`. Optimality means `IsOptimalFeedback`
for the population `dX = X (μ(X) - h) dt + σ X dB`: from every positive initial stock the
feedback attains a common almost sure value of `liminf_{T → ∞} T⁻¹ ∫₀ᵀ Φ(X(t) h(t)) dt`,
bounding that of each `[0,M]`-valued strategy adapted to the natural filtration of `B`.

* For `Φ(y) = y`, an optimal feedback is zero up to and including a positive threshold and
  `M` above it. Its value is at most the supremum of `y μ(y)` over `y ≥ 0`.
* Let `Φ` be nonnegative and continuous on `[0,∞)`, with `Φ(0) = 0` and `Φ(y)/yⁿ → 0` at
  infinity for some natural `n`. For convex `C¹` yields of this growth, an optimal feedback
  takes only the values `0` and `M`. It can be chosen with the same single-threshold form if
  `G(y) = Φ(yM) (1 - 2 μ(y)/σ²) - yM Φ'(yM)` has a unique local extremum on `(0,∞)` and
  that extremum is a minimum.
* Under the same continuity, sign, zero and growth conditions, for strictly concave `C²`
  yields an optimal feedback is continuous on `(0,∞)`. There is a classical `C²` solution
  `V` there of `max_{0 ≤ u ≤ M} [y (μ(y) - u) V'(y) + σ² y² V''(y)/2 + Φ(yu)] = ρ` for
  its value `ρ`. The feedback is the inverse marginal yield at `V'(y)` divided by `y`,
  clipped to `[0,M]`: use `0` for `V'(y) ≥ Φ'(0)`, `M` for `V'(y) ≤ Φ'(yM)`, and invert
  `Φ'` on `[0,yM]` in between. At zero the derivative of `Φ` is one-sided.

Source: [A. Hening, D. H. Nguyen, S. C. Ungureanu and T. K. Wong, *Asymptotic harvesting of
populations in random environments* (Assumptions 2.1–2.2, Theorems 2.1, 3.1 and 3.2,
Theorems A.1–A.2, (A.6) and (B.1))][hening2018harvesting]. -/
theorem_wanted optimal_ergodic_harvesting (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (μ : ℝ → ℝ) (σ M : ℝ) (hσ : 0 < σ) (hM : 0 < M)
    (hlip : LocallyLipschitzOn (Ici 0) μ) (hdec : AntitoneOn μ (Ici 0))
    (hlim : Tendsto μ atTop atBot)
    (hpeak : ∃! y : ℝ, 0 ≤ y ∧ IsMaxOn (fun z ↦ z * μ z) (Ici 0) y)
    (hpersist : 0 < μ 0 - σ ^ 2 / 2) :
    let F := Filtration.natural B fun t ↦ (hBm t).stronglyMeasurable
    let optimal := IsOptimalFeedback P F B μ σ M
    let threshold := fun a y : ℝ ↦ if y ≤ a then 0 else M
    (∃ (a : ℝ) (ρ : ℝ≥0), 0 < a ∧ optimal id (threshold a) ρ ∧
      (ρ : ℝ) ≤ sSup ((fun y ↦ y * μ y) '' Ici 0)) ∧
    ∀ Φ : ℝ → ℝ, MapsTo Φ (Ici 0) (Ici 0) → ContinuousOn Φ (Ici 0) → Φ 0 = 0 →
      (∃ n : ℕ, Tendsto (fun y ↦ Φ y / y ^ n) atTop (𝓝 0)) →
      (ContDiffOn ℝ 1 Φ (Ici 0) → ConvexOn ℝ (Ici 0) Φ →
        let G := fun y ↦ Φ (y * M) * (1 - 2 / σ ^ 2 * μ y) - y * M * deriv Φ (y * M)
        ∃ v ρ, optimal Φ v ρ ∧ (∀ y ≥ 0, v y = 0 ∨ v y = M) ∧
          ((∃ z > 0, IsLocalMin G z ∧ ∀ y > 0, IsLocalExtr G y → y = z) →
            ∃ a > 0, ∀ y ≥ 0, v y = threshold a y)) ∧
      (ContDiffOn ℝ 2 Φ (Ici 0) → StrictConcaveOn ℝ (Ici 0) Φ →
        ∃ v ρ V, optimal Φ v ρ ∧ ContinuousOn v (Ioi 0) ∧ ContDiffOn ℝ 2 V (Ioi 0) ∧
          ∀ y > 0,
            let q := deriv V y
            let d := derivWithin Φ (Ici 0)
            let H := fun u ↦ y * (μ y - u) * q + σ ^ 2 * y ^ 2 / 2 * deriv (deriv V) y +
              Φ (y * u)
            IsGreatest (H '' Icc 0 M) (ρ : ℝ) ∧
              v y = if d 0 ≤ q then 0 else if q ≤ d (y * M) then M
                else Function.invFunOn d (Icc 0 (y * M)) q / y)

end WantedExt.Biology.ErgodicHarvestingWanted
