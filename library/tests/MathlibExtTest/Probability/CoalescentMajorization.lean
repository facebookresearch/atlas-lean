/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoalescentMajorization
import Mathlib.Tactic

/-!
# Tests for coalescence in bins

A third particle distinguishes two three-bin laws that a collision of two particles
cannot distinguish. Their descending partial sums cross, so neither law majorizes the other.
One law has a bin of probability zero; the other has full support.
-/

open Finset ProbabilityTheory.Occupancy
open scoped ENNReal
noncomputable section

private def left : PMF (Fin 3) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (![0, 1 / 2, 1 / 2] i)) (by
    norm_num [Fin.sum_univ_succ, ← ENNReal.ofReal_add])

private def right : PMF (Fin 3) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (![2 / 3, 1 / 6, 1 / 6] i)) (by
    norm_num [Fin.sum_univ_succ, ← ENNReal.ofReal_add])

private def survives {d : ℕ} (p : PMF (Fin d)) (k : ℕ) : ℝ :=
  (countLaw p k ∅).expect (fun j ↦ if 1 < j.val then 1 else 0)

private lemma left_two : survives left 2 = 1 / 2 := by
  rw [survives, countLaw_survival_eq left 1]
  norm_num [left, Fin.sum_univ_succ, PMF.ofFintype_apply, ENNReal.toReal_ofReal]

private lemma right_two : survives right 2 = 1 / 2 := by
  rw [survives, countLaw_survival_eq right 1]
  norm_num [right, Fin.sum_univ_succ, PMF.ofFintype_apply, ENNReal.toReal_ofReal]

/-- Observing just pairs gives exactly the same survival probability. -/
example : survives left 2 = survives right 2 := left_two.trans right_two.symm

private lemma left_three : survives left 3 = 3 / 4 := by
  rw [survives, countLaw_survival_eq left 2]
  norm_num [left, Fin.sum_univ_succ, PMF.ofFintype_apply, ENNReal.toReal_ofReal]

private lemma right_three : survives right 3 = 25 / 36 := by
  rw [survives, countLaw_survival_eq right 2]
  norm_num [right, Fin.sum_univ_succ, PMF.ofFintype_apply, ENNReal.toReal_ofReal]

/-- A triple distinguishes the laws, even up to arbitrary permutation of bin labels. -/
example : univ.val.map (fun i ↦ (left i).toReal) ≠ univ.val.map (fun i ↦ (right i).toReal) := by
  intro he
  have h := (masses_eq_iff_countLaw_survival left right).1 he 2 (by decide) (by decide)
  change survives left 3 = survives right 3 at h
  rw [left_three, right_three] at h
  norm_num at h

/-- Coalescence is slower for the uniform law even if it starts with more particles. -/
example (t : ℕ) : survival (List.replicate t left) 2 ≤
    survival (List.replicate t (PMF.uniformFintype (Fin 3))) 3 :=
  survival_replicate_le (majorizes_uniform left) (by decide) t

/-- With a single bin, survival after zero rounds from one particle has probability zero. -/
example : survival ([] : List (PMF (Fin 1))) 1 = 0 := by
  norm_num [survival, population, PMF.expect_eq_sum, PMF.pure_apply, Fin.sum_univ_succ]

/-- A time-dependent schedule can change its bin weights between rounds. -/
example (f : Fin 4 → ℝ) (hf : Monotone f) :
    (population [left, right] 2).expect f ≤
      (population [PMF.uniformFintype (Fin 3), PMF.uniformFintype (Fin 3)] 3).expect f :=
  population_expect_le (.cons (majorizes_uniform left) (.cons (majorizes_uniform right) .nil))
    (by decide) hf

-- More particles than bins can enter the first round of a nonempty schedule.
example (f : Fin 4 → ℝ) (hf : Monotone f) :
    ((countLaw left 4 ∅).bind (population [right])).expect f ≤
      ((countLaw (PMF.uniformFintype (Fin 3)) 5 ∅).bind
        (population [PMF.uniformFintype (Fin 3)])).expect f :=
  nonempty_schedule_expect_le (majorizes_uniform left) (.cons (majorizes_uniform right) .nil)
    (by decide) hf
