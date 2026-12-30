/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.SchrammCharacterization

/-! The coordinate and recentering checks need no probabilistic assumptions (the recentered-point
check uses `z ∈ K (s + t) \ K s`); the reflection-in-law test assumes a maximal Loewner chain with
`D_t = ℍ \ K_t`, whole-plane hydrodynamic normalization of the supplied total maps at capacity `2t`,
a driver starting at zero, measurable hull and driver coordinates, and increasing compact hulls
whose law is scale invariant and satisfies the domain Markov property. -/

open MeasureTheory ProbabilityTheory StatMech.SLE
open scoped NNReal ENNReal

example (z : ℂ) : schrammHullCoordinates (fun _ : Unit => ∅) () z = ⊤ := by
  simp [schrammHullCoordinates]

example (z : ℂ) : schrammHullCoordinates (fun _ : Unit => {z}) () z = 0 := by
  simp [schrammHullCoordinates]

example (K : ℝ≥0 → Set ℂ) (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (s : ℝ≥0) :
    schrammMappedFutureHull K W g s 0 = ∅ := by
  simp [schrammMappedFutureHull]

example (K : ℝ≥0 → Set ℂ) (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (s t : ℝ≥0)
    {z : ℂ} (hnew : z ∈ K (s + t)) (hnot : z ∉ K s) :
    g s z - (W s : ℂ) ∈ schrammMappedFutureHull K W g s t :=
  ⟨z, ⟨hnew, hnot⟩, rfl⟩

example {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℝ≥0 → Set ℂ) (W : Ω → ℝ → ℝ)
    (D : Ω → ℝ → Set ℂ) (g : Ω → ℝ → ℂ → ℂ)
    (hHull : ∀ᵐ ω ∂P, ∀ t, IsCompactHull (K ω t))
    (hIncreasing : ∀ᵐ ω ∂P, Monotone (K ω))
    (hDomains : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      D ω t = UpperHalfPlane.upperHalfPlaneSet \ K ω t)
    (hLoewner : ∀ᵐ ω ∂P, SatisfiesMaximalLoewnerEquation (W ω) (D ω) (g ω))
    (hStart : ∀ᵐ ω ∂P, W ω 0 = 0)
    (hCapacity : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, HasHalfPlaneCapacity (g ω t) (2 * t))
    (hHullMeasurable : ∀ (t : ℝ≥0) (z : ℂ),
      Measurable fun ω => Metric.infEDist z (K ω t))
    (hDriverMeasurable : ∀ t : ℝ≥0, Measurable fun ω => W ω t)
    (hScale : ∀ r : ℝ≥0, 0 < r →
      IdentDistrib
        (fun ω => schrammHullCoordinates
          (fun t => (fun z : ℂ => ((r : ℝ) : ℂ) * z) '' K ω t))
        (fun ω => schrammHullCoordinates (fun t => K ω (r ^ 2 * t))) P P)
    (hDomainMarkov : ∀ s : ℝ≥0,
      IdentDistrib
        (fun ω => schrammHullCoordinates (schrammMappedFutureHull (K ω) (W ω) (g ω) s))
        (fun ω => schrammHullCoordinates (K ω)) P P ∧
      IndepFun
        (fun ω => schrammHullCoordinates (schrammMappedFutureHull (K ω) (W ω) (g ω) s))
        (fun ω => schrammHullCoordinates (fun u : Set.Iic s => K ω u)) P) :
    IdentDistrib (fun ω (t : ℝ≥0) => W ω t) (fun ω (t : ℝ≥0) => -W ω t) P P :=
  (schramm_characterization P K W D g hHull hIncreasing hDomains hLoewner hStart hCapacity
    hHullMeasurable hDriverMeasurable hScale hDomainMarkov).2.2.2.2.1
