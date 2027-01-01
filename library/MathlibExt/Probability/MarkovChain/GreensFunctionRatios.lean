/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChainConstruction
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.HittingTime

/-!
# Green's function ratios for a killed Markov chain

At each retained time the joint mass at `(z, y)` factors into the mass at `z` and the
conditional mass at `y`. When the latter is independent of time, summing leaves a common
occupation factor in the numerator and denominator.

## References

* [J. Koskela, D. Spanò and P. A. Jenkins, *Inference and rare event simulation for stopped Markov
  processes via reverse-time sequential Monte Carlo* (arXiv v3, §§2–3,
  Proposition 1)][koskela2016reverse]
* [J. Koskela, D. Spanò and P. A. Jenkins, *Inference and rare event simulation for stopped Markov
  processes via reverse-time sequential Monte Carlo* (2018, pp. 131–144)][koskela2018reverse]
-/

namespace WantedExt.Biology.GreensFunctionRatiosWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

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

end

private lemma measurableSet_retained {S : Type*} [MeasurableSpace S] {T : Set S}
    (hT : MeasurableSet T) (n : ℕ) :
    MeasurableSet {ω : ℕ → S | (n : WithTop ℕ) ≤ hittingAfter (fun j ω => ω j) T 1 ω} := by
  have hX : Adapted (⊤ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → S)))
      (fun j (ω : ℕ → S) => ω j) := fun j => measurable_pi_apply j
  exact (hX.isStoppingTime_hittingAfter hT).measurableSet_ge_of_countable n

private lemma stoppedGreen_eq_tsum {S : Type*} [MeasurableSpace S] (ρ : Measure (ℕ → S))
    {T A : Set S} (hT : MeasurableSet T) (hA : MeasurableSet A) :
    stoppedGreen ρ T A = ∑' n : ℕ,
      ρ {ω | (n : WithTop ℕ) ≤ hittingAfter (fun j ω => ω j) T 1 ω ∧ ω n ∈ A} := by
  let E (n : ℕ) := {ω : ℕ → S | (n : WithTop ℕ) ≤ hittingAfter (fun j ω => ω j) T 1 ω ∧ ω n ∈ A}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_retained hT n).inter (measurable_pi_apply n hA)
  calc
    stoppedGreen ρ T A = ∫⁻ ω, ∑' n, (E n).indicator (1 : (ℕ → S) → ℝ≥0∞) ω ∂ρ := by
      classical simp [stoppedGreen, E, Set.indicator_apply]
    _ = ∑' n, ∫⁻ ω, (E n).indicator 1 ω ∂ρ :=
      lintegral_tsum fun n => (measurable_one.indicator (hE n)).aemeasurable
    _ = _ := tsum_congr fun n => lintegral_indicator_one (hE n)

section

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSingletonClass Z]
  {ρ : Measure (ℕ → Z × Y)} {T : Set (Z × Y)} {z : Z}

private lemma retainedOccupation_singleton :
    retainedOccupation ρ T {z} = ∑' n, ρ (killedCoordinateEvent T n z) := by
  rw [retainedOccupation, Measure.sum_apply _ (measurableSet_singleton z)]
  refine tsum_congr fun n => ?_
  have hm := (measurable_pi_apply (X := fun _ : ℕ => Z × Y) n).fst
  rw [Measure.map_apply hm (measurableSet_singleton z),
    Measure.restrict_apply (hm (measurableSet_singleton z)), Set.inter_comm]
  rfl

-- Disintegrate each retained time slice before taking the sum: a null slice contributes zero.
private lemma stoppedGreen_singleton [MeasurableSingletonClass Y] [IsFiniteMeasure ρ]
    (hT : MeasurableSet T) {ν : Measure Y}
    (hcond : ∀ n, 0 < ρ (killedCoordinateEvent T n z) →
      (cond ρ (killedCoordinateEvent T n z)).map (fun ω => (ω n).2) = ν) (y : Y) :
    stoppedGreen ρ T {(z, y)} = ν {y} * retainedOccupation ρ T {z} := by
  rw [stoppedGreen_eq_tsum ρ hT (measurableSet_singleton _), retainedOccupation_singleton,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  let E := killedCoordinateEvent T n z
  let f := fun (ω : ℕ → Z × Y) => (ω n).2
  have hf : Measurable f := (measurable_pi_apply n).snd
  have hE : MeasurableSet E := (measurableSet_retained hT n).inter
    ((measurable_pi_apply (X := fun _ : ℕ => Z × Y) n).fst (measurableSet_singleton z))
  have heq : {ω | (n : WithTop ℕ) ≤ hittingAfter (fun j ω => ω j) T 1 ω ∧ ω n ∈ ({(z, y)} : Set _)}
      = E ∩ f ⁻¹' {y} := by
    ext ω
    simp [E, f, killedCoordinateEvent, Prod.ext_iff, and_assoc]
  rw [heq]
  change ρ (E ∩ f ⁻¹' {y}) = ν {y} * ρ E
  by_cases h : ρ E = 0
  · rw [h, mul_zero]
    exact measure_mono_null Set.inter_subset_left h
  · rw [← hcond n (pos_iff_ne_zero.mpr h), Measure.map_apply hf (measurableSet_singleton y)]
    exact (cond_mul_eq_inter hE (f ⁻¹' {y}) ρ).symm

end

-- Keep the named hypotheses of the source statement; cancellation only needs the common factor.
set_option linter.unusedVariables false in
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
@[nolint unusedArguments]
public theorem greenRatio_eq_conditionalSamplingRatio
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
          (π z {y}).toReal / (π z {ybar}).toReal := by
  apply hcsd.mono
  intro z hcond y ybar _ hz hfinite _
  rw [stoppedGreen_singleton hT hcond y, stoppedGreen_singleton hT hcond ybar,
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  exact mul_div_mul_right _ _ (ENNReal.toReal_pos hz.ne' hfinite.ne).ne'

end WantedExt.Biology.GreensFunctionRatiosWanted
