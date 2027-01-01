/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Filtration

@[expose] public section

namespace WantedExt.Biology.CompetitiveLotkaVolterraFixationWanted

open Filter MeasureTheory Set Asymptotics
open scoped Topology NNReal

/-- Density paths, with mutant density first and resident density second. -/
abbrev DensityPath := C(ℝ≥0, ℝ × ℝ)

/-- Mutant fixation: the resident reaches zero while the mutant is still present. -/
def fixationEvent : Set DensityPath :=
  {u | ∃ t : ℝ≥0, (u t).2 = 0 ∧ 0 < (u t).1}

/-- The competitive diffusion generator in density coordinates. The two variance terms
are diagonal: there is no mixed second derivative, as the Brownian drivers are independent.
The formula is totalized outside the positive parameter domain. -/
noncomputable def densityGenerator (β γ a b c d M : ℝ)
    (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  let x := u.1
  let y := u.2
  let μX := x * (β - γ - x / a - y / b)
  let μY := y * (β - γ - x / c - y / d)
  let vX := x / M * (β + γ + x / a + y / b)
  let vY := y / M * (β + γ + x / c + y / d)
  μX * (fderiv ℝ f u) (1, 0) + μY * (fderiv ℝ f u) (0, 1) +
    vX / 2 * (fderiv ℝ (fderiv ℝ f) u) (1, 0) (1, 0) +
    vY / 2 * (fderiv ℝ (fderiv ℝ f) u) (0, 1) (0, 1)

/-- The canonical density process's natural filtration. -/
noncomputable def densityFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace DensityPath) :=
  Filtration.natural (fun t (u : DensityPath) => u t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)

/-- A probability law solving the competitive diffusion's martingale problem for every
nonnegative initial density. Paths are continuous and nonnegative, each zero coordinate is
absorbing, and fixation is null measurable. Compactly supported `C²` test functions carry
Mathlib's martingale property, including integrability. This specifies the diffusion law
through its generator rather than assuming that an arbitrary backward-equation solution
is a hitting probability. Birth/death and competition parameter restrictions are supplied
by the wanted declaration. -/
def IsCompetitiveLaw (β γ a b c d M : ℝ)
    (law : ℝ → ℝ → Measure DensityPath) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    IsProbabilityMeasure (law x y) ∧ NullMeasurableSet fixationEvent (law x y) ∧
    (∀ᵐ u ∂law x y, u 0 = (x, y) ∧
      (∀ t, 0 ≤ (u t).1 ∧ 0 ≤ (u t).2) ∧
      (∀ s t, s ≤ t →
        ((u s).1 = 0 → (u t).1 = 0) ∧ ((u s).2 = 0 → (u t).2 = 0))) ∧
    (∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Martingale (fun t (u : DensityPath) => f (u t) - f (u 0) -
        ∫ r in (0 : ℝ)..(t : ℝ),
          densityGenerator β γ a b c d M f (u (Real.toNNReal r)))
        densityFiltration (law x y))

/-- Fixation probability from frequency `p` and total density `z`, hence initial densities
`p*z` and `(1-p)*z`. Its probability interpretation uses `0 ≤ p ≤ 1`, `z > 0`, and a
competitive law; the real measure value is totalized for arbitrary laws. -/
noncomputable def fixationProbability (law : ℝ → ℝ → Measure DensityPath) (p z : ℝ) : ℝ :=
  (law (p * z) ((1 - p) * z)).real fixationEvent

/-- Pull back the density generator by `p=x/(x+y)`, `z=x+y`. On `z > 0` this is the
transformed backward generator; no value at zero total density is used. -/
noncomputable def frequencyGenerator (β γ a b c d M : ℝ)
    (φ : ℝ → ℝ → ℝ) (p z : ℝ) : ℝ :=
  densityGenerator β γ a b c d M
    (fun u => φ (u.1 / (u.1 + u.2)) (u.1 + u.2)) (p * z, (1 - p) * z)

/-- The bounded `C²` backward boundary problem on positive total density. -/
def IsFixationSolution (β γ a b c d M : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (fun u : ℝ × ℝ => φ u.1 u.2) (Ioo 0 1 ×ˢ Ioi 0) ∧
  ContinuousOn (fun u : ℝ × ℝ => φ u.1 u.2) (Icc 0 1 ×ˢ Ioi 0) ∧
  (∀ p z, p ∈ Icc 0 1 → 0 < z → φ p z ∈ Icc 0 1) ∧
  (∀ p z, p ∈ Ioo 0 1 → 0 < z → frequencyGenerator β γ a b c d M φ p z = 0) ∧
  (∀ z, 0 < z → φ 0 z = 0 ∧ φ 1 z = 1)

/-- The coexistence-frequency denominator. -/
noncomputable def coexistenceDenominator (a b c d : ℝ) : ℝ :=
  (b - d) + b * d / (a * c) * (c - a)

/-- The equilibrium frequency, used only with a nonzero denominator and `b ≠ d`.
In particular, this totalized formula is not used to define neutral coexistence. -/
noncomputable def coexistenceFrequency (a b c d : ℝ) : ℝ :=
  (b - d) / coexistenceDenominator a b c d

/-- Selection parameter `ε = 1 - d/b`. -/
noncomputable def selectionParameter (b d : ℝ) : ℝ := 1 - d / b

/-- The first-order approximation, written without the singular coexistence ratio.
For positive `a, b, c, d` with nonzero coexistence denominator and `b ≠ d`, its correction equals
`p*(1-p)*(1-p/pStar)*(1-d/b)*ψ(z)`. This form also makes varying `a` meaningful
when a coexistence denominator vanishes. -/
noncomputable def firstOrderFixation (ψ : ℝ → ℝ) (a b c d p z : ℝ) : ℝ :=
  p + p * (1 - p) *
    ((1 - p) * selectionParameter b d - p * d * (1 / a - 1 / c)) * ψ z

/-- Equation (10), with classical derivatives on the open positive half-line. -/
def IsCorrectionProfile (β γ d M : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 ψ (Ioi 0) ∧
  (∀ z, 0 < z →
    0 = z + 1 / M + z * ((β - γ) * d - z) * deriv ψ z -
      3 / (z * M) * ((β + γ) * d + z) * ψ z +
      z / (2 * M) * ((β + γ) * d + z) * deriv (deriv ψ) z) ∧
  Tendsto ψ (𝓝[>] 0) (𝓝 0) ∧ ψ ~[atTop] Real.log ∧
  (∀ z, 0 < z → 0 < ψ z)

/-- **Weak-selection fixation in a competitive Lotka–Volterra diffusion.**
For a family approaching neutral competition with reference strength `d`, the fixation
probability has the displayed first-order correction with a frequency-independent, positive
profile satisfying Equation (10), vanishing at zero and asymptotic to `log z` at infinity.

Here “negligible” has a quantitative second-order interpretation: `ε → 0`, `ε` is eventually
nonzero, and each of the other three neglected products is `O(ε²)`. Thus all four products
are negligible relative to first order. The remainder is pointwise for each fixed `p,z`;
a separate remainder statement is given at the moving coexistence frequency. Positive
competition parameters and nonnegative death rate ensure the stated diffusion domain.
The eventual interior-frequency and nonzero-denominator hypotheses avoid totalized division
at the neutral matrix. They concern the perturbations, not the neutral model itself.

The coexistence identity, sign comparison, monotonicity in `a`, and population-size sign
invariance concern the first-order approximation. They assert no exact strict inequality for
the full probability in the presence of a second-order remainder. The neutral probability
is an exact statement about the same martingale-problem diffusion.

Source: P. Czuppon and A. Traulsen, “Fixation probabilities in populations under demographic
fluctuations”, Journal of Mathematical Biology 77 (2018), 1233–1277,
https://doi.org/10.1007/s00285-018-1251-9, Sections 2–3, Theorem 1, Equation (10),
Lemma 1, Corollary 1, Equation (11), and Appendices A–E. -/
theorem_wanted weak_selection_fixation {ι : Type*} (l : Filter ι) [NeBot l]
    (β γ d M : ℝ) (hγ : 0 ≤ γ) (hβγ : γ < β) (hd : 0 < d) (hM : 0 < M)
    (a b c : ι → ℝ) (law : ι → ℝ → ℝ → Measure DensityPath)
    (hpositive : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i)
    (hmodel : ∀ i, IsCompetitiveLaw β γ (a i) (b i) (c i) d M (law i))
    (ha : Tendsto a l (𝓝 d)) (hb : Tendsto b l (𝓝 d)) (hc : Tendsto c l (𝓝 d))
    (hε : Tendsto (fun i => selectionParameter (b i) d) l (𝓝 0))
    (hcoexistence : ∀ᶠ i in l, b i ≠ d ∧ coexistenceDenominator (a i) (b i) (c i) d ≠ 0 ∧
      coexistenceFrequency (a i) (b i) (c i) d ∈ Ioo 0 1)
    (hweak₂ : (fun i => selectionParameter (b i) d * (2 - d / c i - d / b i))
      =O[l] (fun i => selectionParameter (b i) d ^ 2))
    (hweak₃ : (fun i => selectionParameter (b i) d * (1 + d / a i - 2 * d / b i))
      =O[l] (fun i => selectionParameter (b i) d ^ 2))
    (hweak₄ : (fun i => selectionParameter (b i) d *
      (1 / coexistenceFrequency (a i) (b i) (c i) d - 2))
      =O[l] (fun i => selectionParameter (b i) d ^ 2)) :
    (∀ i, IsFixationSolution β γ (a i) (b i) (c i) d M (fixationProbability (law i))) ∧
    (∀ neutralLaw : ℝ → ℝ → Measure DensityPath,
      IsCompetitiveLaw β γ d d d d M neutralLaw →
      ∀ p z, p ∈ Icc 0 1 → 0 < z → fixationProbability neutralLaw p z = p) ∧
    ∃ ψ : ℝ → ℝ, IsCorrectionProfile β γ d M ψ ∧
      (∀ p z, p ∈ Icc 0 1 → 0 < z →
        (fun i => fixationProbability (law i) p z -
          (p + p * (1 - p) * (1 - p / coexistenceFrequency (a i) (b i) (c i) d) *
            selectionParameter (b i) d * ψ z))
          =O[l] (fun i => selectionParameter (b i) d ^ 2)) ∧
      (∀ z, 0 < z →
        (fun i => fixationProbability (law i) (coexistenceFrequency (a i) (b i) (c i) d) z -
          coexistenceFrequency (a i) (b i) (c i) d)
          =O[l] (fun i => selectionParameter (b i) d ^ 2)) ∧
      (∀ a₀ b₀ c₀ : ℝ, 0 < a₀ → 0 < b₀ → 0 < c₀ → b₀ ≠ d →
        coexistenceDenominator a₀ b₀ c₀ d ≠ 0 → ∀ p z : ℝ,
          firstOrderFixation ψ a₀ b₀ c₀ d p z =
            p + p * (1 - p) * (1 - p / coexistenceFrequency a₀ b₀ c₀ d) *
              selectionParameter b₀ d * ψ z) ∧
      (∀ a₀ b₀ c₀ : ℝ, 0 < a₀ → 0 < b₀ → 0 < c₀ → b₀ ≠ d →
        coexistenceDenominator a₀ b₀ c₀ d ≠ 0 → ∀ z : ℝ,
          firstOrderFixation ψ a₀ b₀ c₀ d (coexistenceFrequency a₀ b₀ c₀ d) z =
            coexistenceFrequency a₀ b₀ c₀ d) ∧
      (∀ a₀ b₀ c₀ p z : ℝ, 0 < a₀ → 0 < b₀ → 0 < c₀ → b₀ ≠ d →
        coexistenceDenominator a₀ b₀ c₀ d ≠ 0 → p ∈ Ioo 0 1 →
        p < coexistenceFrequency a₀ b₀ c₀ d → 0 < z →
          (p < firstOrderFixation ψ a₀ b₀ c₀ d p z ↔ d < b₀)) ∧
      (∀ b₀ c₀ p z : ℝ, 0 < b₀ → 0 < c₀ → p ∈ Ioo 0 1 → 0 < z →
        StrictMonoOn (fun a₀ => firstOrderFixation ψ a₀ b₀ c₀ d p z) (Ioi 0)) ∧
      (∀ a₀ b₀ c₀ p z₁ z₂ : ℝ, 0 < a₀ → 0 < b₀ → 0 < c₀ →
        p ∈ Icc 0 1 → 0 < z₁ → 0 < z₂ →
          SignType.sign (firstOrderFixation ψ a₀ b₀ c₀ d p z₁ - p) =
            SignType.sign (firstOrderFixation ψ a₀ b₀ c₀ d p z₂ - p))

end WantedExt.Biology.CompetitiveLotkaVolterraFixationWanted
