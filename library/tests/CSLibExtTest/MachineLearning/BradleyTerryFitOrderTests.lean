/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BradleyTerryFitOrder
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Tests for what a Bradley–Terry fit ranks

One prompt and three answers `0`, `1`, `2`, with `p(0, 1) = p(0, 2) = 51/100` and
`p(1, 2) = 99/100`: the answer `0` beats both others.

* Under the uniform sampling law, the win rates are `38/75 ≈ 0.507`, `0.66` and `1/3`, so every
  minimizer ranks the answer `1` above the answer `0`.
* Under the sampling law `(1/10, 89/100, 1/100)`, which puts most of its mass on the answer `1`,
  the win rates are `0.509`, `0.5039` and `0.0629`, so every minimizer ranks the answer `0` first.
-/

open Cslib.MachineLearning

namespace CSLibExtTest.MachineLearning.BradleyTerryFitOrder

-- The preferences: `p y y'` is the probability that `y` is preferred to `y'`.
private noncomputable def p : Unit → Fin 3 → Fin 3 → ℝ := fun _ =>
  ![![1 / 2, 51 / 100, 51 / 100], ![49 / 100, 1 / 2, 99 / 100], ![49 / 100, 1 / 100, 1 / 2]]

private theorem hp1 : ∀ x, PMF.pure () x ≠ 0 → ∀ y y', p x y y' + p x y' y = 1 := by
  intro x _ y y'
  fin_cases y <;> fin_cases y' <;> norm_num [p]

-- The sampling law with the weights `w`, for one prompt.
private noncomputable def law (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) :
    Unit → PMF (Fin 3) := fun _ =>
  PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (hw i).le, h1, ENNReal.ofReal_one])

private theorem law_apply {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (y : Fin 3) :
    (law w hw h1 () y).toReal = w y := by
  rw [law, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw y).le]

private theorem law_ne_zero {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) :
    ∀ x, PMF.pure () x ≠ 0 → ∀ y, law w hw h1 x y ≠ 0 := fun x _ y => by
  rw [law, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact hw y

/-! ### The uniform sampling law -/

private noncomputable def uniform : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

private theorem uniform_pos : ∀ i, 0 < uniform i := fun i => by
  fin_cases i <;> norm_num [uniform]

private theorem uniform_sum : ∑ i, uniform i = 1 := by
  simp [Fin.sum_univ_three, uniform]
  norm_num

-- The answer `0` beats both others, but every minimizer ranks the answer `1` above it.
example (r : Unit × Fin 3 → ℝ) (hr : ∀ r' : Unit × Fin 3 → ℝ,
    bradleyTerryPopulationLoss (PMF.pure ()) (law uniform uniform_pos uniform_sum) p r ≤
      bradleyTerryPopulationLoss (PMF.pure ()) (law uniform uniform_pos uniform_sum) p r') :
    1 / 2 < p () 0 1 ∧ 1 / 2 < p () 0 2 ∧ r ((), 0) < r ((), 1) := by
  have h := (le_iff_score_le_and_unique (PMF.pure ()) _ p hp1 (law_ne_zero _ _) hr
    (x := ()) (by simp)).1 1 0
  refine ⟨by norm_num [p], by norm_num [p], not_le.1 fun hle => ?_⟩
  have := h.1 hle
  simp only [law_apply, Fin.sum_univ_three, p, uniform] at this
  norm_num at this

/-! ### A sampling law concentrated on the answer `1` -/

private noncomputable def skewed : Fin 3 → ℝ := ![1 / 10, 89 / 100, 1 / 100]

private theorem skewed_pos : ∀ i, 0 < skewed i := fun i => by
  fin_cases i <;> norm_num [skewed]

private theorem skewed_sum : ∑ i, skewed i = 1 := by
  simp [Fin.sum_univ_three, skewed]
  norm_num

-- With the same preferences, every minimizer ranks the answer `0` first.
example (r : Unit × Fin 3 → ℝ) (hr : ∀ r' : Unit × Fin 3 → ℝ,
    bradleyTerryPopulationLoss (PMF.pure ()) (law skewed skewed_pos skewed_sum) p r ≤
      bradleyTerryPopulationLoss (PMF.pure ()) (law skewed skewed_pos skewed_sum) p r') :
    r ((), 1) < r ((), 0) ∧ r ((), 2) < r ((), 0) := by
  have h := (le_iff_score_le_and_unique (PMF.pure ()) _ p hp1 (law_ne_zero _ _) hr
    (x := ()) (by simp)).1
  refine ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
  · have := (h 0 1).1 hle
    simp only [law_apply, Fin.sum_univ_three, p, skewed] at this
    norm_num at this
  · have := (h 0 2).1 hle
    simp only [law_apply, Fin.sum_univ_three, p, skewed] at this
    norm_num at this

end CSLibExtTest.MachineLearning.BradleyTerryFitOrder
