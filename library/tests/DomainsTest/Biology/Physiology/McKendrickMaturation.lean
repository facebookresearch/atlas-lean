/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.McKendrickMaturation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-!
# Tests for the McKendrick maturation model

The model pair of admissible parameters is the general pair, and its two predicates are the
age-structured and the delay solution predicates. The general pair also applies to parameters that
are not admissible: with zero birth constant, zero ageing rate and zero data, and the influx
`F (u, v) = u ^ 2 + v ^ 2`, the zero population solves the delay problem, and the zero density with
the zero population solves the age-structured equations.
-/

namespace DomainsTest.Biology.McKendrickMaturation

open MeasureTheory WantedExt.Biology.McKendrickMaturationWanted

-- For admissible parameters, the model pair is the general pair.
example (p : Parameters) (hp : AdmissibleParameters p) :
    mckendrick_maturation_model p hp = maturationModels p :=
  rfl

-- Its first predicate is the age-structured solution predicate.
example (p : Parameters) (hp : AdmissibleParameters p) (n : ℝ → ℝ → ℝ) (x : ℝ → ℝ) :
    (mckendrick_maturation_model p hp).1.1 n x ↔ IsAgeStructuredSolution p n x :=
  (mckendrick_maturation_model p hp).2.1 n x

-- Its second predicate is the delay solution predicate.
example (p : Parameters) (hp : AdmissibleParameters p) (x : ℝ → ℝ) :
    (mckendrick_maturation_model p hp).1.2 x ↔ IsDelaySolution p x :=
  (mckendrick_maturation_model p hp).2.2 x

/-- Parameters that are not admissible: zero birth constant, ageing rate, mortality, density,
clearance and data, the influx `F (u, v) = u ^ 2 + v ^ 2` and the clearance bound `1`. -/
private noncomputable def degenerate : Parameters where
  V _ := 0
  μ _ := 0
  K _ := 0
  F q := q.1 ^ 2 + q.2 ^ 2
  γ _ := 0
  β := 0
  t₀ := 0
  Vmin := 0
  Vmax := 0
  Vstar := 0
  γmax := 1
  f _ := 0
  x₀ := 0
  ρ _ := 0

-- The degenerate parameters are not admissible: the birth constant is not positive.
example : ¬ AdmissibleParameters degenerate :=
  fun h => lt_irrefl _ h.birth_positive

-- For them, the zero population solves the delay problem of the general pair.
example : (maturationModels degenerate).1.2 fun _ => 0 := by
  rw [(maturationModels degenerate).2.2]
  have hkernel : ∀ t, delayKernel degenerate (fun _ => 0) t = fun _ => 0 := by
    intro t
    funext φ
    simp [delayKernel, degenerate]
  refine
    { mature_initial_continuous := continuousWithinAt_const
      influx_C1 := (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
      clearance_C1 := contDiff_const
      influx_positive := ?_
      influx_zero := by simp [degenerate]
      clearance_bound := fun _ => by simp [degenerate]
      history_bounded := ⟨0, fun _ _ => by simp [degenerate]⟩
      history_uniformContinuous := uniformContinuous_const.uniformContinuousOn
      mortality_interval_integrable := fun _ _ _ _ => intervalIntegrable_const
      delay_absolute_integrable := fun t _ => by rw [hkernel t]; exact integrableOn_zero
      mature_equation := fun t _ => ?_
      history := fun _ _ => rfl }
  · intro u v huv
    change 0 < u ^ 2 + v ^ 2
    rcases huv with hu | hv
    · positivity
    · positivity
  · have h : degenerate.F (0, delayInflux degenerate (fun _ => 0) t) -
        degenerate.γ 0 * 0 = 0 := by
      simp [delayInflux, degenerate]
    rw [h]
    exact hasDerivAt_const t 0

-- For them, the zero density and the zero population solve the age-structured equations of the
-- general pair.
example : (maturationModels degenerate).1.1 (fun _ _ => 0) fun _ => 0 := by
  rw [(maturationModels degenerate).2.1]
  have hsurv : ∀ a, survival degenerate a = 1 := fun a => by simp [survival, degenerate]
  refine
    { density_continuous := continuousOn_const
      mature_initial_continuous := continuousWithinAt_const
      survival_positive := fun a _ => by rw [hsurv a]; exact one_pos
      coupling_integrable := fun t => by simp
      transport := fun t _ a _ => ⟨0, 0, hasDerivAt_const t 0, hasDerivAt_const a 0, by simp⟩
      birth_boundary := fun t _ => by simp [degenerate]
      initial_density := fun a _ => by simp [degenerate]
      mature_equation := fun t _ => ?_
      mature_initial := rfl }
  have h : degenerate.F (0, maturationInflux degenerate (fun _ _ => 0) t) -
      degenerate.γ 0 * 0 = 0 := by
    simp [maturationInflux, degenerate]
  rw [h]
  exact hasDerivAt_const t 0

end DomainsTest.Biology.McKendrickMaturation
