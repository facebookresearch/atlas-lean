/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.TwoSwitchIdentification

/-!
# Tests for identifying Bernoulli probabilities from one light and two switches

In the product model on `Fin 2 → Bool`, the switches are the two coordinates. The pairs
`(1/2, 1/2)` and `(1/4, 1)` give the same law of the light, so the light does not identify `p`.
At `p = 0` the record of the first switch and the light has the same law for `q = 0` and
`q = 1`, so that record does not identify `q` on the whole unit square. For `p = 1/2` the record
distinguishes `q = 1/2` from `q = 1/4`.
-/

namespace MathlibExtTest.Probability.Statistics.TwoSwitchIdentification

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics
open scoped NNReal

/-- Parameter pairs `(p, q)` in the unit square. -/
private abbrev Square := {x : ℝ≥0 × ℝ≥0 // x.1 ≤ 1 ∧ x.2 ≤ 1}

/-- The two Bernoulli laws of a parameter pair. -/
private noncomputable def marginals (θ : Square) : Fin 2 → Measure Bool :=
  ![StatMech.bernoulliMeasure θ.1.1 θ.2.1, StatMech.bernoulliMeasure θ.1.2 θ.2.2]

private instance (θ : Square) (i : Fin 2) : IsProbabilityMeasure (marginals θ i) := by
  fin_cases i
  · change IsProbabilityMeasure (StatMech.bernoulliMeasure θ.1.1 θ.2.1)
    infer_instance
  · change IsProbabilityMeasure (StatMech.bernoulliMeasure θ.1.2 θ.2.2)
    infer_instance

/-- The product model: the two switches are the coordinates of `Fin 2 → Bool`. -/
private noncomputable def model (θ : Square) : Measure (Fin 2 → Bool) :=
  Measure.pi (marginals θ)

private instance (θ : Square) : IsProbabilityMeasure (model θ) := by
  unfold model
  infer_instance

/-- The coordinates are independent under the product model. -/
private theorem iIndepFun_model (θ : Square) :
    iIndepFun (fun (i : Fin 2) (ω : Fin 2 → Bool) => ω i) (model θ) :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

/-- The first coordinate has the Bernoulli law `p`. -/
private theorem hasLaw_zero (θ : Square) :
    HasLaw (fun ω : Fin 2 → Bool => ω 0) (StatMech.bernoulliMeasure θ.1.1 θ.2.1) (model θ) :=
  ⟨(measurable_pi_apply 0).aemeasurable, (measurePreserving_eval (marginals θ) 0).map_eq⟩

/-- The second coordinate has the Bernoulli law `q`. -/
private theorem hasLaw_one (θ : Square) :
    HasLaw (fun ω : Fin 2 → Bool => ω 1) (StatMech.bernoulliMeasure θ.1.2 θ.2.2) (model θ) :=
  ⟨(measurable_pi_apply 1).aemeasurable, (measurePreserving_eval (marginals θ) 1).map_eq⟩

/-- The law of the light under the product model. -/
private noncomputable def lightLaw (θ : Square) : Measure Bool :=
  (model θ).map fun ω => ω 0 && ω 1

/-- The law of the first switch and the light under the product model. -/
private noncomputable def recordLaw (θ : Square) : Measure (Bool × Bool) :=
  (model θ).map fun ω => (ω 0, ω 0 && ω 1)

/-- Two parameters give the same law of the light exactly when their products agree. -/
private theorem lightLaw_eq_iff (θ θ' : Square) :
    lightLaw θ = lightLaw θ' ↔ (θ.1.1 : ℝ) * θ.1.2 = θ'.1.1 * θ'.1.2 :=
  (one_light_two_switches_identification model (fun θ => θ.1.1) (fun θ => θ.1.2)
    (fun θ => θ.2.1) (fun θ => θ.2.2) (fun i ω => ω i) iIndepFun_model hasLaw_zero
    hasLaw_one).1 θ θ'

/-- On `p > 0` the record determines the pair. -/
private theorem pair_eq_of_recordLaw_eq (θ θ' : Square) (h : 0 < θ.1.1)
    (hr : recordLaw θ = recordLaw θ') : θ.1.1 = θ'.1.1 ∧ θ.1.2 = θ'.1.2 :=
  (one_light_two_switches_identification model (fun θ => θ.1.1) (fun θ => θ.1.2)
    (fun θ => θ.2.1) (fun θ => θ.2.2) (fun i ω => ω i) iIndepFun_model hasLaw_zero
    hasLaw_one).2.2.2.1 θ θ' h hr

/-- At `p = 0` the record is constant. -/
private theorem recordLaw_eq_dirac (θ : Square) (h : θ.1.1 = 0) :
    recordLaw θ = Measure.dirac (false, false) :=
  (one_light_two_switches_identification model (fun θ => θ.1.1) (fun θ => θ.1.2)
    (fun θ => θ.2.1) (fun θ => θ.2.2) (fun i ω => ω i) iIndepFun_model hasLaw_zero
    hasLaw_one).2.2.2.2 θ h

/-- The pair `(1/2, 1/2)`. -/
private noncomputable def halfHalf : Square :=
  ⟨(1 / 2, 1 / 2), by rw [← NNReal.coe_le_coe]; norm_num, by rw [← NNReal.coe_le_coe]; norm_num⟩

/-- The pair `(1/4, 1)`. -/
private noncomputable def quarterOne : Square :=
  ⟨(1 / 4, 1), by rw [← NNReal.coe_le_coe]; norm_num, le_rfl⟩

/-- The pairs `(1/2, 1/2)` and `(1/4, 1)` have the same product `1/4`, so they give the same law
of the light. -/
example : lightLaw halfHalf = lightLaw quarterOne :=
  (lightLaw_eq_iff halfHalf quarterOne).mpr (by simp [halfHalf, quarterOne]; norm_num)

/-- So the light alone does not identify `p`. -/
example : ¬ IsIdentifiedBy lightLaw (fun θ => (θ.1.1 : ℝ)) :=
  not_isIdentifiedBy_of_eq_of_ne
    ((lightLaw_eq_iff halfHalf quarterOne).mpr (by simp [halfHalf, quarterOne]; norm_num))
    (by simp [halfHalf, quarterOne])

/-- The pairs `(0, 0)` and `(0, 1)`. -/
private def zeroZero : Square := ⟨(0, 0), zero_le_one, zero_le_one⟩

private def zeroOne : Square := ⟨(0, 1), zero_le_one, le_rfl⟩

/-- At `p = 0` the record is `(false, false)` almost surely. -/
example : recordLaw zeroOne = Measure.dirac (false, false) :=
  recordLaw_eq_dirac zeroOne rfl

/-- So the record does not identify `q` on the whole unit square. -/
example : ¬ IsIdentifiedBy recordLaw (fun θ => (θ.1.2 : ℝ)) :=
  not_isIdentifiedBy_of_eq_of_ne
    ((recordLaw_eq_dirac zeroZero rfl).trans (recordLaw_eq_dirac zeroOne rfl).symm)
    (by simp [zeroZero, zeroOne])

/-- The pair `(1/2, 1/4)`. -/
private noncomputable def halfQuarter : Square :=
  ⟨(1 / 2, 1 / 4), by rw [← NNReal.coe_le_coe]; norm_num, by rw [← NNReal.coe_le_coe]; norm_num⟩

/-- For `p = 1/2 > 0` the record distinguishes `q = 1/2` from `q = 1/4`. -/
example : recordLaw halfHalf ≠ recordLaw halfQuarter := fun h => by
  have hq := (pair_eq_of_recordLaw_eq halfHalf halfQuarter (by simp [halfHalf]) h).2
  rw [← NNReal.coe_inj] at hq
  norm_num [halfHalf, halfQuarter] at hq

end MathlibExtTest.Probability.Statistics.TwoSwitchIdentification
