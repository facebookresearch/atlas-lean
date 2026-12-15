/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.RisksWithAndWithoutElimination

open MeasureTheory Cslib.MachineLearning.GraphicalModels
open WantedExt.Biology.RisksWithAndWithoutEliminationWanted

open scoped ENNReal NNReal

-- Event time `∞` stands for no event: no noise value has such a first event by a finite time.
example {α : Type*} {n : ℕ} {U : Fin n → Type*} (M : FiniteSCM α n U) (treatment : Fin n)
    (assignment : Fin 2 → α) (eventLabel : (Fin n → α) → ℕ) (t : ℝ≥0) (a : Fin 2) (j : ℕ) :
    firstEventBy M treatment assignment (fun _ => ⊤) eventLabel t a j = ∅ := by
  ext u
  simp [firstEventBy]

section Risks

variable {α : Type*} {n : ℕ} {U : Fin n → Type*} [∀ k, MeasurableSpace (U k)]
    (M : FiniteSCM α n U) (μ : Measure ((k : Fin n) → U k)) [IsProbabilityMeasure μ]
    (t : ℝ≥0) (treatment outcome : Fin n) (assignment : Fin 2 → α)
    (hAssignment : Function.Injective assignment)
    (eventTime : (Fin n → α) → ℝ≥0∞) (eventLabel : (Fin n → α) → ℕ)
    (hLabels : ∀ x, eventTime x ≠ ⊤ → eventLabel x = 1 ∨ eventLabel x = 2)
    (W : Finset (Fin n)) (w : Fin n → α) (hTreatment : treatment ∉ W)
    (hElimination : ∀ a,
      firstEventBy (M.doSet W w) treatment assignment eventTime eventLabel t a 2 = ∅)
    (readout : α → ℝ)
    (hBinary : ∀ a u,
      (M.doSet W w).potentialOutcome treatment (assignment a) outcome readout u = 0 ∨
      (M.doSet W w).potentialOutcome treatment (assignment a) outcome readout u = 1)
    (hTarget : ∀ a u,
      (M.doSet W w).potentialOutcome treatment (assignment a) outcome readout u = 1 ↔
        u ∈ firstEventBy (M.doSet W w) treatment assignment eventTime eventLabel t a 1)
    (hF : ∀ a, MeasurableSet
      (firstEventBy M treatment assignment eventTime eventLabel t a 1))
    (hG : ∀ a, MeasurableSet {u |
      (M.doSet W w).potentialOutcome treatment (assignment a) outcome readout u = 1})

-- The risk without elimination is the probability of a target first event by `t`.
example (a : Fin 2) :
    (risksWithAndWithoutElimination M μ t treatment outcome assignment hAssignment eventTime
      eventLabel hLabels W w hTreatment hElimination readout hBinary hTarget hF hG).val.1 a =
      μ.real (firstEventBy M treatment assignment eventTime eventLabel t a 1) :=
  rfl

-- The controlled-direct-effect contrast compares the risks under elimination, treated minus
-- untreated.
example :
    (risksWithAndWithoutElimination M μ t treatment outcome assignment hAssignment eventTime
      eventLabel hLabels W w hTreatment hElimination readout hBinary hTarget hF hG).val.2.2.2 =
      μ.real {u |
          (M.doSet W w).potentialOutcome treatment (assignment 1) outcome readout u = 1} -
        μ.real {u |
          (M.doSet W w).potentialOutcome treatment (assignment 0) outcome readout u = 1} :=
  rfl

-- Each risk is a probability, so it lies in `[0, 1]`.
example (a : Fin 2) :
    0 ≤ (risksWithAndWithoutElimination M μ t treatment outcome assignment hAssignment eventTime
      eventLabel hLabels W w hTreatment hElimination readout hBinary hTarget hF hG).val.1 a ∧
    (risksWithAndWithoutElimination M μ t treatment outcome assignment hAssignment eventTime
      eventLabel hLabels W w hTreatment hElimination readout hBinary hTarget hF hG).val.1 a ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

end Risks
