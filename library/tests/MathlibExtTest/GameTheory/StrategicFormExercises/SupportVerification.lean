/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.GameTheory.StrategicFormExercises.MixedDominance
import MathlibExt.GameTheory.LemkeHowson

/-!
# Week 6 exercises: Nash verification by support

Clients of `MixedNashExistence.isMixedNash_iff_support`,
`MixedNashExistence.IsMixedNash.pureExpectedPayoff_eq`,
`MixedNashExistence.isMixedNash_iff_forall_pureExpectedPayoff_le` and
`LemkeHowsonWanted.isBimatrixNash_iff`.

The row player's utilities are `(1,1)` for T and M and `(v,v)` for B; the column player's
utility is `0`. In `supportProfile` the row player mixes T and M half-half and the column
player plays L.

## Exercises

* `supportGame_isMixedNash_iff`: the profile is a mixed Nash equilibrium exactly when
  `v ≤ 1`.
* `supportGame_tie_isMixedNash`, `supportGame_tie_payoff_eq`: at `v = 1` the unplayed B ties the
  supported actions; that is allowed, and each supported action earns the equilibrium value.
* `supportGame_profitable_deviation`, `supportGame_not_isMixedNash`: at `v = 2` the unplayed B
  is a profitable deviation, so the equal supported utilities do not suffice.
* `supportGame_support_violation`: the same failure read through the support condition.
* `supportBimatrix_isBimatrixNash_iff`: the same classification in bimatrix form.
* `unit_isMixedNash`: with one action each, every mixed profile is a mixed Nash equilibrium;
  no full-support or positivity hypothesis is involved.
-/

namespace MathlibExtTest.GameTheory.StrategicFormExercises

open MathlibExt.GameTheory
open MathlibExt.GameTheory.StrategicGame
open MathlibExt.GameTheory.MixedNashExistence
open MathlibExt.GameTheory.LemkeHowsonWanted (IsBimatrixNash isBimatrixNash_iff bestResponses₁
  bestResponses₂)
open Convexity

/-- Row utilities `(1,1)`, `(1,1)` and `(v,v)`. -/
def supportTable (v : ℝ) : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![1, 1], ![v, v]]

/-- The row-table game with utilities `supportTable v`. -/
def supportGame (v : ℝ) : StrategicGame (Fin 2) RowColAct := rowTableGame (supportTable v)

/-- Row mixes T and M half-half; column plays L. -/
noncomputable def supportProfile : ∀ j, StdSimplex ℝ (RowColAct j) :=
  (piFinTwoEquiv fun j => StdSimplex ℝ (RowColAct j)).symm (halfTM, StdSimplex.single (0 : Fin 2))

@[simp] theorem supportProfile_zero : supportProfile 0 = halfTM := rfl

@[simp] theorem supportProfile_one : supportProfile 1 = StdSimplex.single (0 : Fin 2) := rfl

theorem supportGame_pure_row (v : ℝ) (a : Fin 3) :
    pureExpectedPayoff (supportGame v).payoff supportProfile 0 a = supportTable v a 0 := by
  rw [supportGame, rowTableGame_pureExpectedPayoff]
  simp [StdSimplex.weights_single]

theorem supportGame_expected_row (v : ℝ) :
    expectedPayoff (supportGame v).payoff supportProfile 0 = 1 := by
  rw [expectedPayoff_eq_sum]
  change ∑ a : Fin 3, _ = _
  obtain ⟨h0, h1, h2⟩ := halfTM_weights
  simp [Fin.sum_univ_three, supportGame_pure_row, h0, h1, h2, supportTable]
  norm_num

theorem supportGame_pure_col (v : ℝ) (b : RowColAct 1) :
    pureExpectedPayoff (supportGame v).payoff supportProfile 1 b = 0 :=
  rowTableGame_expectedPayoff_one _ _

theorem supportGame_expected_col (v : ℝ) :
    expectedPayoff (supportGame v).payoff supportProfile 1 = 0 :=
  rowTableGame_expectedPayoff_one _ _

/-- **Classification.** The half-half T/M profile is a mixed Nash equilibrium exactly when the
unplayed B earns at most the supported value `1`. -/
theorem supportGame_isMixedNash_iff (v : ℝ) :
    IsMixedNash (supportGame v).payoff supportProfile ↔ v ≤ 1 := by
  rw [isMixedNash_iff_forall_pureExpectedPayoff_le, Fin.forall_fin_two]
  simp only [supportGame_expected_row, supportGame_expected_col, supportGame_pure_col, le_refl,
    implies_true, and_true]
  constructor
  · intro h
    have := h (2 : Fin 3)
    rwa [supportGame_pure_row] at this
  · intro hv a
    change Fin 3 at a
    rw [supportGame_pure_row]
    fin_cases a <;> simp [supportTable, hv]

/-- An unplayed tie is allowed. -/
theorem supportGame_tie_isMixedNash : IsMixedNash (supportGame 1).payoff supportProfile :=
  (supportGame_isMixedNash_iff 1).2 le_rfl

/-- At the tie, each supported action earns the equilibrium value. -/
theorem supportGame_tie_payoff_eq :
    pureExpectedPayoff (supportGame 1).payoff supportProfile 0 (0 : Fin 3) =
      expectedPayoff (supportGame 1).payoff supportProfile 0 :=
  supportGame_tie_isMixedNash.pureExpectedPayoff_eq (by simp [halfTM_weights.1])

/-- At `v = 2` the unplayed B earns `2`, more than the equilibrium candidate's `1`. -/
theorem supportGame_profitable_deviation :
    expectedPayoff (supportGame 2).payoff supportProfile 0 <
      pureExpectedPayoff (supportGame 2).payoff supportProfile 0 (2 : Fin 3) := by
  rw [supportGame_expected_row, supportGame_pure_row]
  simp [supportTable]

/-- Negative client: equal utilities on the support do not make a Nash equilibrium. -/
theorem supportGame_not_isMixedNash : ¬ IsMixedNash (supportGame 2).payoff supportProfile := by
  rw [supportGame_isMixedNash_iff]
  norm_num

/-- Through the support condition: T is played, yet B earns more against the column's L. -/
theorem supportGame_support_violation :
    (supportProfile 0).weights (0 : Fin 3) ≠ 0 ∧
      pureExpectedPayoff (supportGame 2).payoff supportProfile 0 (0 : Fin 3) <
        pureExpectedPayoff (supportGame 2).payoff supportProfile 0 (2 : Fin 3) ∧
      ¬ IsMixedNash (supportGame 2).payoff supportProfile := by
  refine ⟨by simp [halfTM_weights.1], ?_, fun h => ?_⟩
  · rw [supportGame_pure_row, supportGame_pure_row]
    simp [supportTable]
  · have := (isMixedNash_iff_support _ _).1 h 0 (0 : Fin 3) (by simp [halfTM_weights.1])
      (2 : Fin 3)
    rw [supportGame_pure_row, supportGame_pure_row] at this
    norm_num [supportTable] at this

/-- **Bimatrix form.** With row matrix `supportTable v` and zero column matrix, the half-half
T/M row mixture against L is a bimatrix Nash equilibrium exactly when `v ≤ 1`. -/
theorem supportBimatrix_isBimatrixNash_iff (v : ℝ) :
    IsBimatrixNash (supportTable v) (fun _ _ => 0) (halfTM : StdSimplex ℝ (Fin 3))
      (StdSimplex.single 0) ↔ v ≤ 1 := by
  rw [isBimatrixNash_iff]
  obtain ⟨h0, h1, h2⟩ := halfTM_weights
  change halfTM.weights (0 : Fin 3) = 1 / 2 at h0
  change halfTM.weights (1 : Fin 3) = 1 / 2 at h1
  change halfTM.weights (2 : Fin 3) = 0 at h2
  simp [bestResponses₁, bestResponses₂, Fin.forall_fin_succ, Fin.sum_univ_two,
    StdSimplex.weights_single, supportTable, h0, h1, h2]

/-- A mixed strategy over a single action is the point mass. -/
theorem stdSimplex_unit_eq (τ : StdSimplex ℝ Unit) : τ = StdSimplex.single () := by
  rw [← StdSimplex.weights_inj]
  ext
  have h := τ.total_of_fintype
  rw [Fintype.sum_unique] at h
  simp [h, StdSimplex.weights_single]

/-- **Singleton boundary.** When every player has one action, every mixed profile is a mixed
Nash equilibrium, for every payoff function. -/
theorem unit_isMixedNash {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → (ι → Unit) → ℝ)
    (σ : ι → StdSimplex ℝ Unit) : IsMixedNash u σ := by
  intro i τ
  rw [stdSimplex_unit_eq τ, ← stdSimplex_unit_eq (σ i), Function.update_eq_self]

end MathlibExtTest.GameTheory.StrategicFormExercises
