/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.MaximalThresholdedKendallTau
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability

/-! # Optimal detection boundary for signal-level colocalization -/

@[expose] public noncomputable section

namespace WantedExt.Biology.OptimalDetectionBoundaryWanted

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Probability.Statistics
open scoped Topology

def jointCDF (μ : Measure (ℝ × ℝ)) (x y : ℝ) : ℝ :=
  μ.real {p | p.1 ≤ x ∧ p.2 ≤ y}

def regularLaw (μ : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
    Continuous (cdf (μ.map Prod.fst)) ∧ Continuous (cdf (μ.map Prod.snd))

def nullLaw (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ x y : ℝ, jointCDF μ x y = cdf (μ.map Prod.fst) x * cdf (μ.map Prod.snd) y

def signalMass (μ : Measure (ℝ × ℝ)) (η : ℝ × ℝ) : ℝ :=
  μ.real {p | η.1 < p.1 ∧ η.2 < p.2}

def signalLaw (μ : Measure (ℝ × ℝ)) (η : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  cond μ {p | η.1 < p.1 ∧ η.2 < p.2}

def signalTau (μ : Measure (ℝ × ℝ)) (η : ℝ × ℝ) : ℝ :=
  kendallTau (signalLaw μ η)

def alternativeLaw (μ : Measure (ℝ × ℝ)) : Prop :=
  ∃ η : ℝ × ℝ, 0 < signalMass μ η ∧
    (∀ x y : ℝ, cdf ((signalLaw μ η).map Prod.fst) x *
      cdf ((signalLaw μ η).map Prod.snd) y ≤ jointCDF (signalLaw μ η) x y) ∧
    ∃ x y : ℝ, cdf ((signalLaw μ η).map Prod.fst) x *
      cdf ((signalLaw μ η).map Prod.snd) y < jointCDF (signalLaw μ η) x y

def signalStrength (μ : Measure (ℝ × ℝ)) (S : Set (ℝ × ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ η ∈ S, r = signalMass μ η * signalTau μ η ^ 2}

def consistencyThresholds (μ : Measure (ℝ × ℝ)) (δ : ℝ) : Set (ℝ × ℝ) :=
  {η | 0 < signalMass μ η ∧ 0 < signalTau μ η ∧
    1 / 2 + δ ≤ cdf (μ.map Prod.fst) η.1 ∧
    1 / 2 + δ ≤ cdf (μ.map Prod.snd) η.2}

def detectionRate (n : ℕ) : ℝ :=
  Real.log (Real.log (n : ℝ)) / (n : ℝ)

def nullQuantile (α : ℝ) (n : ℕ) (q : WithBot ℝ) : Prop :=
  ∀ μ : Measure (ℝ × ℝ), regularLaw μ → nullLaw μ →
    1 - α ≤ (Measure.pi fun _ : Fin n => μ).real
      {x | maximalThresholdedKendall (List.ofFn x) ≤ q} ∧
    ∀ r : WithBot ℝ, r < q →
      (Measure.pi fun _ : Fin n => μ).real
        {x | maximalThresholdedKendall (List.ofFn x) ≤ r} < 1 - α

def levelTest (α : ℝ) (ψ : (n : ℕ) → (Fin n → ℝ × ℝ) → ℝ) : Prop :=
  (∀ n, Measurable (ψ n)) ∧ (∀ n x, ψ n x ∈ Set.Icc 0 1) ∧
    ∀ (n : ℕ) (μ : Measure (ℝ × ℝ)), regularLaw μ → nullLaw μ →
      (∫ x, ψ n x ∂(Measure.pi fun _ : Fin n => μ)) ≤ α

/-- **Optimal detection boundary for signal-level colocalization.** At fixed level
`0 < α < 1`, samples of size `n` have product law `μₙⁿ`, where each `μₙ` is a
probability law on real pixel pairs with continuous marginal CDFs.
`signalTau` is the imported population Kendall tau of the law conditioned on
an upper signal region.

For fixed `0 < δ < 1/2`, let `Sδ` contain exactly the positive-mass thresholds
with positive conditional concordance and both marginal CDFs at least `1/2 + δ`.
If `sup_{Sδ} V T² / (log(log n) / n)` tends to positive infinity, the test that
rejects when the imported full maximal thresholded Kendall statistic exceeds
its null lower `(1 - α)`-quantile has rejection probability tending to one.
The quantile includes its atom in acceptance; rejection is strictly above it.
The imported statistic retains inclusive cutoffs, zero contributions from ties,
and negative infinity for fewer than two retained observations.

There is `c > 0` such that every sequence of measurable, possibly randomized
tests with rejection values in `[0, 1]` and level at most `α` at every sample
size under every continuous-marginal null law has a sequence of colocalization
alternatives: each law has a positive-mass upper signal region whose conditional
law is positively quadrant dependent, strictly somewhere. These alternatives have
`sup_{V > 0} V T² ≥ c log(log n) / n` eventually, and
acceptance probability at least `1 - α - εₙ` eventually, for some nonnegative
`εₙ → 0`. The alternatives may depend on the entire test sequence. The two
supremum domains differ; an empty strength domain has supremum zero.

Source: Shulei Wang, Ellen T. Arena, Kevin W. Eliceiri and Ming Yuan,
"Automated and Robust Quantification of Colocalization in Dual-Color
Fluorescence Microscopy: A Nonparametric Statistical Approach",
IEEE Transactions on Image Processing 27 (2018), 622–636,
https://doi.org/10.1109/tip.2017.2763821;
arXiv:1710.00965, Section 3, Theorem 1,
https://doi.org/10.48550/arXiv.1710.00965.
The positive-concordance restriction and fixed marginal margin are additional
page hypotheses. Limits are along natural sample sizes tending to infinity. -/
public theorem_wanted optimal_detection_boundary (α : ℝ) (hα : α ∈ Set.Ioo 0 1) :
    (∀ (δ : ℝ), δ ∈ Set.Ioo 0 (1 / 2) →
      ∀ (μ : ℕ → Measure (ℝ × ℝ)),
        (∀ n, regularLaw (μ n)) →
        ∀ (q : ℕ → WithBot ℝ), (∀ n, nullQuantile α n (q n)) →
          Tendsto (fun n => signalStrength (μ n) (consistencyThresholds (μ n) δ) /
            detectionRate n) atTop atTop →
          Tendsto (fun n => (Measure.pi fun _ : Fin n => μ n).real
            {x | q n < maximalThresholdedKendall (List.ofFn x)}) atTop (𝓝 1)) ∧
    ∃ c : ℝ, 0 < c ∧
      ∀ ψ : (n : ℕ) → (Fin n → ℝ × ℝ) → ℝ, levelTest α ψ →
        ∃ μ : ℕ → Measure (ℝ × ℝ),
          (∀ n, regularLaw (μ n) ∧ alternativeLaw (μ n)) ∧
          ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
            ∀ᶠ n in atTop,
              c * detectionRate n ≤ signalStrength (μ n) {η | 0 < signalMass (μ n) η} ∧
              1 - α - ε n ≤ ∫ x, (1 - ψ n x) ∂(Measure.pi fun _ : Fin n => μ n)

end WantedExt.Biology.OptimalDetectionBoundaryWanted
