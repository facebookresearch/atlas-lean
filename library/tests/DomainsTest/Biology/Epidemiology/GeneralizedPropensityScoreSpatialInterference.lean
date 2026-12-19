/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.GeneralizedPropensityScoreSpatialInterference

import Mathlib.Tactic.Linarith

/-!
# Conditional-mean contrasts for both spatial propensity scores

## Main results

`DomainsTest.Biology.Epidemiology.GeneralizedPropensityScoreSpatialInterference.mean_increment`
derives the conditional potential-mean contrast between exposure pairs `(1, 2)`
and `(4, 6)` for both score representations, with direct slope `2` and spillover slope `3`.

`DomainsTest.Biology.Epidemiology.GeneralizedPropensityScoreSpatialInterference.increment_of_identification`
extracts this contrast from the common conditional-mean version.

Source: A. Giffin, B. J. Reich, S. Yang et al., "Generalized propensity score
approach to causal inference with spatial interference", Biometrics (2022),
https://doi.org/10.1111/biom.13745, assumptions 1–5, equations (1)–(3),
Theorem 1 and Corollary 1.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.GeneralizedPropensityScoreSpatialInterference

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted
open scoped ENNReal

private theorem increment_of_identification {Ω S : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → ℝ × ℝ) (potential : (ℝ × ℝ) → Ω → ℝ) (Y : Ω → ℝ)
    (score : Ω → S) (hscore : Measurable score)
    (h : ScoreIdentifies μ E potential Y 1 2 3 score hscore) :
    (fun ω => (μ[potential (4, 6) | MeasurableSpace.comap score inferInstance]) ω -
      (μ[potential (1, 2) | MeasurableSpace.comap score inferInstance]) ω) =ᵐ[μ]
        fun _ => 18 := by
  obtain ⟨mean, _, hfixed, _, ⟨adjustment, _, hform⟩, _⟩ := h.2
  filter_upwards [hfixed (4, 6), hfixed (1, 2)] with ω hhi hlo
  have hi := hform (score ω) (4, 6)
  have lo := hform (score ω) (1, 2)
  change mean (score ω, (4, 6)) = 1 + 2 * 4 + 3 * 6 + adjustment (score ω) at hi
  change mean (score ω, (1, 2)) = 1 + 2 * 1 + 3 * 2 + adjustment (score ω) at lo
  change _ - _ = (18 : ℝ)
  linarith

/-- `DomainsTest.Biology.Epidemiology.GeneralizedPropensityScoreSpatialInterference.mean_increment`
uses both score conclusions to obtain a conditional mean increment of `18` for
exposure changes of `3` and `4`, with slopes `2` and `3`. -/
public theorem mean_increment
    {Ω D F C : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MetricSpace D] [MeasurableSpace D] [MeasurableSpace F] [MeasurableSpace C]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure D)
    (kernel : ℝ → ℝ) (hkernel : Measurable kernel)
    (hkernel_bounds : ∀ d : ℝ, 0 ≤ d → 0 ≤ kernel d ∧ kernel d ≤ 1)
    (field : F → D → ℝ) (A : Ω → F) (X : Ω → C)
    (hA : Measurable A) (hX : Measurable X)
    (hexposure : ∀ s, Measurable (spatialExposure ν kernel field s))
    (hspill : ∀ s, ∀ᵐ ω ∂μ,
      IntegrableOn (fun t => kernel (dist s t) * field (A ω) t) {t | t ≠ s} ν)
    (fieldPotential : D → F → Ω → ℝ)
    (potential : D → (ℝ × ℝ) → Ω → ℝ) (Y : D → Ω → ℝ)
    (hfactor : ∀ s a ω,
      fieldPotential s a ω = potential s (spatialExposure ν kernel field s a) ω)
    (hpotential : ∀ s a, Measurable (potential s a))
    (hY : ∀ s, Integrable (Y s) μ)
    (hunconfounded : ∀ s a, CondIndepFun
      (MeasurableSpace.comap X inferInstance) hX.comap_le (potential s a) A μ)
    (density : D → C → (ℝ × ℝ) → ℝ≥0∞)
    (hmeas_density : ∀ s, Measurable (density s).uncurry)
    (hdensity : ∀ s, ∀ᵐ x ∂μ.map X,
      condDistrib (fun ω => spatialExposure ν kernel field s (A ω)) X μ x =
        volume.withDensity (density s x))
    (hpositive : ∀ s, ∀ᵐ x ∂μ.map X,
      ∀ᵐ a ∂μ.map (fun ω => spatialExposure ν kernel field s (A ω)),
        0 < density s x a)
    (hconsistency : ∀ s, ∀ᵐ ω ∂μ,
      Y s ω = potential s (spatialExposure ν kernel field s (A ω)) ω)
    (h : C → D → ℝ) (error : D → Ω → ℝ)
    (hh : ∀ s, Measurable (fun x => h x s))
    (hh_integrable : ∀ s, Integrable (fun ω => h (X ω) s) μ)
    (herror : ∀ s, Integrable (error s) μ)
    (herror_indep : ∀ s, IndepFun (error s) (fun ω => (A ω, X ω)) μ)
    (hmodel : ∀ s, ∀ᵐ ω ∂μ, ∀ a : ℝ × ℝ,
      potential s a ω = 1 + 2 * a.1 + 3 * a.2 + h (X ω) s + error s ω) :
    (∀ s,
      (fun ω => (μ[potential s (4, 6) | MeasurableSpace.comap
        (fun ω => volume.withDensity (density s (X ω))) inferInstance]) ω -
        (μ[potential s (1, 2) | MeasurableSpace.comap
          (fun ω => volume.withDensity (density s (X ω))) inferInstance]) ω) =ᵐ[μ]
            fun _ => 18) ∧
    (∀ (r : ℕ) (parameter : D → C → Fin r → ℝ)
      (family : (Fin r → ℝ) → (ℝ × ℝ) → ℝ≥0∞),
      (∀ s, Measurable (parameter s)) → Measurable family.uncurry →
      (∀ θ, ∫⁻ a, family θ a ∂volume = 1) → Function.Injective family →
      (∀ s, ∀ᵐ x ∂μ.map X,
        condDistrib (fun ω => spatialExposure ν kernel field s (A ω)) X μ x =
          volume.withDensity (family (parameter s x))) →
      ∀ s,
        (fun ω => (μ[potential s (4, 6) | MeasurableSpace.comap
          (fun ω => parameter s (X ω)) inferInstance]) ω -
          (μ[potential s (1, 2) | MeasurableSpace.comap
            (fun ω => parameter s (X ω)) inferInstance]) ω) =ᵐ[μ]
              fun _ => 18) := by
  have hresult := generalizedPropensityScore_spatialInterference μ ν kernel hkernel
    hkernel_bounds field A X hA hX hexposure hspill fieldPotential potential Y hfactor
    hpotential hY hunconfounded density hmeas_density hdensity hpositive hconsistency
    1 2 3 h error hh hh_integrable herror herror_indep hmodel
  constructor
  · intro s
    exact increment_of_identification μ _ (potential s) (Y s) _ _ (hresult.1 s)
  · intro r parameter family hp hf hmass hinjective hlaw s
    exact increment_of_identification μ _ (potential s) (Y s) _ _
      (hresult.2 r parameter family hp hf hmass hinjective hlaw s (hp s))

end DomainsTest.Biology.Epidemiology.GeneralizedPropensityScoreSpatialInterference
