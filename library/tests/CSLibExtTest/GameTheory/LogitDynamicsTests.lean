/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.GameTheory.LogitDynamics

/-!
# Tests for the logit dynamics of a potential game

* In a two-player coordination game, both players pay the potential, so each logit revision is
  reversible with respect to the Gibbs law of the potential and leaves it invariant.
* In matching pennies, which has no exact potential, no law makes both logit revisions reversible
  when `β ≠ 0`.
-/

namespace CSLibExtTest.GameTheory.LogitDynamics

open Function MeasureTheory ProbabilityTheory Cslib.MachineLearning.Sampling
  Cslib.MachineLearning.Sampling.SimulatedAnnealing MathlibExt.GameTheory.PotentialGame
  Cslib.GameTheory.LogitDynamics

/-- Coordination: each player pays `1` unless the two strategies agree. -/
noncomputable def mismatch (x : Fin 2 → Bool) : ℝ := if x 0 = x 1 then 0 else 1

-- Test section: an identical-interest game, where every player pays the potential.
example (β : ℝ) (i : Fin 2) :
    (pmfKernel (logitRevision (fun _ => mismatch) β i)).IsReversible
        (gibbs mismatch β⁻¹).toMeasure ∧
      (pmfKernel (logitRevision (fun _ => mismatch) β i)).Invariant
        (gibbs mismatch β⁻¹).toMeasure :=
  ((logitRevision_eq_gibbsStep_and_isExactPotential (fun _ => mismatch) β).1 mismatch
    (fun _ _ _ => rfl) i).2

/-- Matching pennies: player `0` pays `1` unless the strategies agree, player `1` pays `1` when
they agree. -/
noncomputable def pennies (i : Fin 2) (x : Fin 2 → Bool) : ℝ :=
  if i = 0 then (if x 0 = x 1 then 0 else 1) else (if x 0 = x 1 then 1 else 0)

-- Test section: matching pennies has no exact potential; around the four-cycle of unilateral
-- deviations the cost changes add up to `4`, while the potential changes add up to `0`.
theorem not_isExactPotential_pennies (Φ : (Fin 2 → Bool) → ℝ) :
    ¬ IsExactPotential pennies Φ := by
  intro h
  have h1 := h ![true, true] 0 false
  have h2 := h ![false, true] 1 false
  have h3 := h ![false, false] 0 true
  have h4 := h ![true, false] 1 true
  have e1 : update ![true, true] 0 false = ![false, true] := by decide
  have e2 : update ![false, true] 1 false = ![false, false] := by decide
  have e3 : update ![false, false] 0 true = ![true, false] := by decide
  have e4 : update ![true, false] 1 true = ![true, true] := by decide
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  simp [pennies] at h1 h2 h3 h4
  linarith

-- Test section: hence, by the converse, no law makes both logit revisions of matching pennies
-- reversible.
example (β : ℝ) (hβ : β ≠ 0) (π : PMF (Fin 2 → Bool)) :
    ¬ ∀ i, (pmfKernel (logitRevision pennies β i)).IsReversible π.toMeasure := fun h =>
  not_isExactPotential_pennies _
    ((logitRevision_eq_gibbsStep_and_isExactPotential pennies β).2 hβ π h).2.1

end CSLibExtTest.GameTheory.LogitDynamics
