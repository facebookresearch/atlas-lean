/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SignatureOnsetCovariance
import Mathlib.Tactic.Ring

/-!
# Mixed first-onset probabilities for two diseases
-/

namespace DomainsTest.Biology.Epidemiology.SignatureOnsetCovariance

open Domains.Biology.Epidemiology.SignatureMixtureDiseaseHazard
open MeasureTheory ProbabilityTheory

variable {K T P : ℕ} (p : Parameters 1 2 K T P)

-- The covariance under a two-point law is the product of the two changes
-- in conditional probability, weighted by the product of the mixing masses.
example (z : Bool → CalibratedLatents 1 2 K T p.calibration) (q : unitInterval)
    (A B : Set (Fin (T + 1))) :
    let μ := bernoulliMeasure true false q
    let ν := fun ω =>
      ((signatureMixtureDiseaseHazardWithGaussianProcessLoadings p).conditionalOnsets (z ω) 0 :
        Measure (Fin 2 → Fin (T + 1)))
    let a := fun ω => (diseaseOnsetLaw (hazard (z ω) 0 0) : Measure (Fin (T + 1))).real A
    let b := fun ω => (diseaseOnsetLaw (hazard (z ω) 0 1) : Measure (Fin (T + 1))).real B
    (∫ ω, (ν ω).real {u | u 0 ∈ A ∧ u 1 ∈ B} ∂μ) -
        (∫ ω, a ω ∂μ) * (∫ ω, b ω ∂μ) =
      (q : ℝ) * (1 - q) * (a true - a false) * (b true - b false) := by
  intro μ ν a b
  have h := mixedOnset_covariance p μ z 0 0 1 (by decide) A B
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
  apply h.trans
  change covariance a b μ = _
  simp only [covariance, μ, integral_bernoulliMeasure, smul_eq_mul]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

-- A fixed latent realization leaves even the two no-onset events independent.
example (z : CalibratedLatents 1 2 K T p.calibration) :
    let ν := ((signatureMixtureDiseaseHazardWithGaussianProcessLoadings p).conditionalOnsets z 0 :
      Measure (Fin 2 → Fin (T + 1)))
    (∫ _ : Ω, ν.real {u | u 0 ∈ ({Fin.last T} : Set _) ∧ u 1 ∈ ({Fin.last T} : Set _)} ∂μ) =
      (diseaseOnsetLaw (hazard z 0 0) : Measure (Fin (T + 1))).real {Fin.last T} *
      (diseaseOnsetLaw (hazard z 0 1) : Measure (Fin (T + 1))).real {Fin.last T} := by
  have h := mixedOnset_covariance p μ (fun _ => z) 0 0 1 (by decide) {Fin.last T} {Fin.last T}
    aestronglyMeasurable_const aestronglyMeasurable_const
  rw [covariance_const_left, sub_eq_zero] at h
  simpa only [integral_const, probReal_univ, one_smul] using h

-- The empty event gives zero covariance for any measurable second probability.
example (z : Ω → CalibratedLatents 1 2 K T p.calibration) (B : Set (Fin (T + 1)))
    (hb : AEStronglyMeasurable
      (fun ω => (diseaseOnsetLaw (hazard (z ω) 0 1) : Measure (Fin (T + 1))).real B) μ) :
    let ν := fun ω =>
      ((signatureMixtureDiseaseHazardWithGaussianProcessLoadings p).conditionalOnsets (z ω) 0 :
        Measure (Fin 2 → Fin (T + 1)))
    (∫ ω, (ν ω).real {u | u 0 ∈ (∅ : Set _) ∧ u 1 ∈ B} ∂μ) = 0 := by
  have h := mixedOnset_covariance p μ z 0 0 1 (by decide) ∅ B
    (by simp only [measureReal_empty]; exact aestronglyMeasurable_const) hb
  simpa only [measureReal_empty, integral_zero, zero_mul, sub_zero, covariance_const_left] using h

end DomainsTest.Biology.Epidemiology.SignatureOnsetCovariance
