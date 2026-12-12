/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MarkovChainConstruction
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.HittingTime

/-! # Green's function ratios for a killed Markov chain -/

@[expose] public section

namespace WantedExt.Biology.GreensFunctionRatiosWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open Classical in
/-- Expected number of visits to `A` up to and including `τ_T = inf {n > 0 : X_n ∈ T}`,
the first hit of `T` at a positive time. Time `0` always contributes when `X_0 ∈ A`.
If `T` is never hit at a positive time, all times contribute. -/
noncomputable def stoppedGreen {S : Type*} [MeasurableSpace S]
    (ρ : Measure (ℕ → S)) (T A : Set S) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' n : ℕ,
    if (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧ ω n ∈ A
    then (1 : ℝ≥0∞) else 0 ∂ρ

/-- The event `n ≤ τ_T` and `Z_n = z`, with `τ_T = inf {m > 0 : X_m ∈ T}`.
The first positive-time hit is included, and time `0` is always retained. -/
def killedCoordinateEvent {Z Y : Type*} (T : Set (Z × Y)) (n : ℕ) (z : Z) :
    Set (ℕ → Z × Y) :=
  {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧ (ω n).1 = z}

/-- The occupation measure of retained coordinates, counting times from `0` up to and
including `τ_T = inf {n > 0 : X_n ∈ T}`. If there is no positive-time hit, all times count.
This specifies the measure used for almost every retained coordinate. -/
noncomputable def retainedOccupation {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (ρ : Measure (ℕ → Z × Y)) (T : Set (Z × Y)) : Measure Z :=
  Measure.sum (fun n : ℕ =>
    (ρ.restrict {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω}).map
      (fun ω => (ω n).1))

/-- **Green's function ratios as conditional sampling ratios.** Under the canonical law
of the Markov chain with initial distribution `μ` and transition kernel `P`, let
`τ_T = inf {n > 0 : X_n ∈ T}`, as in the source's Section 2. The stopped occupation counts
time `0` and the first positive-time hit inclusively, even when `X_0 ∈ T`.
Suppose the conditional law of `Y_n` given `Z_n = z` and `n ≤ τ_T` is the same probability law
`π z` at every time with positive conditioning probability, for almost every `z` with respect
to the retained-coordinate occupation measure. Then a transition `(z, y) → (z, ybar)`
has Green's function ratio equal to `π z {y} / π z {ybar}`.

This is the singleton-mass formulation on measurable spaces with measurable singletons.
The target is measurable. The retained-coordinate occupation mass is required to be
positive and finite, and `π z {ybar}` is positive, so both ratios have finite, nonzero
denominators. Green's functions are nonnegative expectations; `toReal` converts these
finite masses to real numbers.

Source: J. Koskela, D. Spanò and P. A. Jenkins, "Inference and rare event simulation for
stopped Markov processes via reverse-time sequential Monte Carlo", arXiv:1603.02834 (2016),
Sections 2–3, Proposition 1 and its proof, https://doi.org/10.48550/arXiv.1603.02834;
Statistics and Computing 28 (2018), 131–144, https://doi.org/10.1007/s11222-017-9722-1.
The hypothesis uses the killed-chain conditional law appearing in the proof, correcting
the printed proposition's unstopped-chain hypothesis. -/
public theorem_wanted greenRatio_eq_conditionalSamplingRatio
    {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass Y]
    (P : Kernel (Z × Y) (Z × Y)) [IsMarkovKernel P]
    (μ : Measure (Z × Y)) [IsProbabilityMeasure μ]
    (T : Set (Z × Y)) (hT : MeasurableSet T)
    (π : Kernel Z Y) [IsMarkovKernel π]
    (hcsd :
      let ρ := MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure P μ
      ∀ᵐ z ∂retainedOccupation ρ T, ∀ n : ℕ,
        0 < ρ (killedCoordinateEvent T n z) →
          (cond ρ (killedCoordinateEvent T n z)).map (fun ω => (ω n).2) = π z) :
    let ρ := MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure P μ
    ∀ᵐ z ∂retainedOccupation ρ T, ∀ (y ybar : Y)
      (hstep : 0 < P (z, y) {(z, ybar)})
      (hz : 0 < retainedOccupation ρ T {z})
      (hfinite : retainedOccupation ρ T {z} < ⊤)
      (hdenom : 0 < π z {ybar}),
        (stoppedGreen ρ T {(z, y)}).toReal / (stoppedGreen ρ T {(z, ybar)}).toReal =
          (π z {y}).toReal / (π z {ybar}).toReal

end WantedExt.Biology.GreensFunctionRatiosWanted
