/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.FisherInformation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance

/-! # Fisher-information bounds for SHAPE conformational ratios -/

@[expose] public section

namespace WantedExt.Biology.ShapeConformationalRatioWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.FisherInformation

noncomputable def unpairedDensity (x : ℝ) : ℝ := exponentialPDFReal 1.46797 x

/-- The empirical center-paired GEV law, with its support restriction. -/
noncomputable def pairedDensity (x : ℝ) : ℝ :=
  let t := 1 + (0.762581 : ℝ) * ((x - 0.0395857) / 0.0492536)
  if 0 < t then
    (1 / (0.0492536 : ℝ)) * t ^ (-1 - 1 / (0.762581 : ℝ)) *
      Real.exp (-(t ^ (-(1 / (0.762581 : ℝ)))))
  else 0

/-- For `0 < p < 1`, the weighted convolution
`x ↦ ∫ y, unpairedDensity (y / p) * pairedDensity ((x - y) / (1 - p)) / (p * (1 - p))`
of the rescaled unpaired and center-paired densities; zero for `p` outside `(0, 1)`. -/
noncomputable def shapeDensity (p x : ℝ) : ℝ :=
  if p ∈ Set.Ioo (0 : ℝ) 1 then
    ∫ y : ℝ, unpairedDensity (y / p) * pairedDensity ((x - y) / (1 - p)) /
      (p * (1 - p))
  else 0

noncomputable def information (p : ℝ) : ℝ := fisherInformation volume shapeDensity p

abbrev Sample (k ℓ : ℕ) := (Fin k → ℝ) × (Fin ℓ → ℝ)

noncomputable def sampleReference (k ℓ : ℕ) : Measure (Sample k ℓ) :=
  (Measure.pi fun _ : Fin k => (volume : Measure ℝ)).prod
    (Measure.pi fun _ : Fin ℓ => (volume : Measure ℝ))

/-- The product `(∏ i, shapeDensity p (x.1 i)) * ∏ j, shapeDensity (1 - p) (x.2 j)` over
`k + ℓ` reactivities: the first group (`k` positions) is unpaired in structure A, the
second (`ℓ` positions) is unpaired in structure B. -/
noncomputable def sampleDensity (k ℓ : ℕ) (p : ℝ) (x : Sample k ℓ) : ℝ :=
  (∏ i : Fin k, shapeDensity p (x.1 i)) *
    ∏ j : Fin ℓ, shapeDensity (1 - p) (x.2 j)

/-- Local unbiasedness and the regularity conditions of `cramerRao_general`. -/
def RegularEstimator (k ℓ : ℕ) (p : ℝ) (T : Sample k ℓ → ℝ) : Prop :=
  Measurable (sampleDensity k ℓ p) ∧
  (∀ᶠ q in 𝓝 p, ∫ x, sampleDensity k ℓ q x ∂sampleReference k ℓ = 1) ∧
  AEStronglyMeasurable (fun x => deriv (fun q => sampleDensity k ℓ q x) p)
    (sampleReference k ℓ) ∧
  Integrable (fun x => deriv (fun q => sampleDensity k ℓ q x) p ^ 2 /
    sampleDensity k ℓ p x) (sampleReference k ℓ) ∧
  AEStronglyMeasurable T (sampleReference k ℓ) ∧
  Integrable (fun x => T x ^ 2 * sampleDensity k ℓ p x) (sampleReference k ℓ) ∧
  (∀ᶠ q in 𝓝 p, ∫ x, T x * sampleDensity k ℓ q x ∂sampleReference k ℓ = q) ∧
  HasDerivAt (fun q => ∫ x, sampleDensity k ℓ q x ∂sampleReference k ℓ)
    (∫ x, deriv (fun q => sampleDensity k ℓ q x) p ∂sampleReference k ℓ) p ∧
  HasDerivAt (fun q => ∫ x, T x * sampleDensity k ℓ q x ∂sampleReference k ℓ)
    (∫ x, T x * deriv (fun q => sampleDensity k ℓ q x) p ∂sampleReference k ℓ) p

theorem pairedDensity_nonneg (x : ℝ) : 0 ≤ pairedDensity x := by
  unfold pairedDensity
  dsimp only
  split_ifs <;> positivity

theorem shapeDensity_nonneg (p x : ℝ) : 0 ≤ shapeDensity p x := by
  unfold shapeDensity
  split_ifs with hp
  · apply integral_nonneg
    intro y
    exact div_nonneg
      (mul_nonneg (exponentialPDFReal_nonneg (by norm_num) _) (pairedDensity_nonneg _))
      (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  · exact le_rfl

theorem sampleDensity_nonneg (k ℓ : ℕ) (p : ℝ) (x : Sample k ℓ) :
    0 ≤ sampleDensity k ℓ p x := by
  exact mul_nonneg (Finset.prod_nonneg fun i _ => shapeDensity_nonneg _ _)
    (Finset.prod_nonneg fun j _ => shapeDensity_nonneg _ _)

theorem cramerRao_sample (k ℓ : ℕ) (p : ℝ) (T : Sample k ℓ → ℝ)
    (h : RegularEstimator k ℓ p T) :
    1 / fisherInformation (sampleReference k ℓ) (sampleDensity k ℓ) p ≤
      ∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ := by
  rcases h with ⟨_, hnorm, hs, hI, hT, hT2, hunbiased, hnorm', hT'⟩
  simpa using cramerRao_general (g := fun q : ℝ => q)
    (sampleDensity_nonneg k ℓ) hnorm hs hI hT hT2 hunbiased hnorm' hT'

/-- Fisher-information limit for estimating a conformational ratio from independent SHAPE
reactivities at positions with different pairing statuses. A single observation is the
weighted sum of independent unpaired and center-paired variables, whose empirical laws are
exponential (rate 1.46797) and GEV (shape 0.762581, scale 0.0492536, location 0.0395857).
With `k` positions unpaired in structure A and `ℓ` in structure B, information is
`k * I(p) + ℓ * I(1-p)`. Local unbiasedness, finite second moment and differentiation under
the integral sign are made explicit in `RegularEstimator`; the Cramér–Rao prerequisite is
already proved, as used by `cramerRao_sample`.

The numerical report `I(1/2) ≈ 2.15` is expressed as a deferred enclosure of radius 0.005
(rounding to two decimal places), not an exact identity. This enclosure itself still needs
a numerical proof. The exact equal-mixture bound is `1 / (n * I(1/2))`; the enclosure gives
the conservative constant 2.155. The source's literal `1 / (2.15 * n)` bound is included
under the additional one-sided certificate `I(1/2) ≤ 2.15`, which the rounded report alone
does not imply. The general bound with `max I(p) I(1-p)` records inverse-linear scaling
in the number `n = k + ℓ` of differing positions, with the conformational ratio fixed.

Source: T. Greenwood and C. E. Heitsch, "Deconvolving RNA Base Pairing Signals",
Section 5, equation (7), Lemma 4, and Introduction, Conclusion 2,
https://doi.org/10.48550/arXiv.1801.03055. -/
public theorem_wanted shape_conformational_ratio_information_bound :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X₁ X₂ : Ω → ℝ) (p : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 →
      HasLaw X₁ (lawOf volume (fun _ : ℝ => unpairedDensity) 0) P →
      HasLaw X₂ (lawOf volume (fun _ : ℝ => pairedDensity) 0) P →
      IndepFun X₁ X₂ P →
      HasLaw (fun ω => p * X₁ ω + (1 - p) * X₂ ω)
        (lawOf volume shapeDensity p) P) ∧
    (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 →
      information p = ∫ x : ℝ,
        deriv (fun q => Real.log (shapeDensity q x)) p ^ 2 * shapeDensity p x) ∧
    |information (1 / 2) - 2.15| ≤ 0.005 ∧
    (∀ (k ℓ : ℕ) (p : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 →
      fisherInformation (sampleReference k ℓ) (sampleDensity k ℓ) p =
        (k : ℝ) * information p + (ℓ : ℝ) * information (1 - p)) ∧
    (∀ (k ℓ : ℕ) (p : ℝ) (T : Sample k ℓ → ℝ),
      0 < k + ℓ → p ∈ Set.Ioo (0 : ℝ) 1 → RegularEstimator k ℓ p T →
      let V := variance T (lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p)
      V = (∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ) ∧
      1 / ((k : ℝ) * information p + (ℓ : ℝ) * information (1 - p)) ≤ V ∧
      1 / ((k + ℓ : ℕ) * max (information p) (information (1 - p))) ≤ V ∧
      (p = 1 / 2 →
        1 / ((k + ℓ : ℕ) * information (1 / 2)) ≤ V ∧
        1 / (2.155 * (k + ℓ : ℕ)) ≤ V ∧
        (information (1 / 2) ≤ 2.15 → 1 / (2.15 * (k + ℓ : ℕ)) ≤ V)))

end WantedExt.Biology.ShapeConformationalRatioWanted
