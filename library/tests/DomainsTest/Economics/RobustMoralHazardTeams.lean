/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.RobustMoralHazardTeams
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for robust moral hazard in teams

Two agents, two outputs of values `0` and `1`, and a known technology in which every action
profile costs nothing and yields the worst output.
* Equal shares of the output value make a budget-balanced contract that aligns the agents'
  interests.
* Paying one agent at the good output and the other at the worst output does not align them.
* The mixed equilibria of the known technology under the equal shares are nonempty, and the
  surplus attains its supremum over them.
-/

open Convexity WantedExt.Economics.RobustMoralHazardTeamsWanted

namespace DomainsTest.Economics.RobustMoralHazardTeams

-- Two outputs, worth `0` and `1`.
private noncomputable def twoOutputs : TeamOutputs (Fin 2) where
  value y := y
  worst := 0
  worst_min y := by fin_cases y <;> simp
  worst_zero := by simp
  max_pos := lt_of_lt_of_le zero_lt_one
    (le_csSup (Set.finite_range _).bddAbove ⟨1, by simp⟩)

-- Every action profile costs nothing and yields the worst output.
private noncomputable def idle : KnownTechnology (Fin 2) (Fin 2) (fun _ => Fin 2) where
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
  dist _ := StdSimplex.single 0
  zero_acts _ := 0
  zero_cost _ := rfl

-- Each agent gets half of the output value.
private noncomputable def equalShares : TeamContract (Fin 2) (Fin 2) where
  pay y _ := (y : ℝ) / 2
  pay_nonneg y _ := by positivity

-- Agent `0` is paid at the good output and agent `1` at the worst output.
private noncomputable def opposed : TeamContract (Fin 2) (Fin 2) where
  pay y i := if i = 0 then (y : ℝ) else 1 - (y : ℝ)
  pay_nonneg y i := by fin_cases y <;> fin_cases i <;> simp

example : (robustMoralHazardInTeams twoOutputs idle equalShares).1.2.1 := by
  refine ((robustMoralHazardInTeams twoOutputs idle equalShares).2.2.2.2.1).mpr fun y => ?_
  simp only [equalShares, twoOutputs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

example : (robustMoralHazardInTeams twoOutputs idle equalShares).1.2.2 :=
  ((robustMoralHazardInTeams twoOutputs idle equalShares).2.2.2.2.2.2.1).mpr
    fun _ _ _ _ h => h.le

example : ¬ (robustMoralHazardInTeams twoOutputs idle opposed).1.2.2 := by
  rw [(robustMoralHazardInTeams twoOutputs idle opposed).2.2.2.2.2.2.1]
  intro h
  have h' := h 0 1 (StdSimplex.single 1) (StdSimplex.single 0)
    (by simp [expectedPay, opposed, Fin.sum_univ_two])
  simp [expectedPay, opposed, Fin.sum_univ_two] at h'
  norm_num at h'

example : (nashEquilibria equalShares idle.toTeamTechnology).Nonempty :=
  ((robustMoralHazardInTeams twoOutputs idle equalShares).2.2.2.2.2.2.2 _
    idle.toTeamTechnology).1

example : ∃ σ ∈ nashEquilibria equalShares idle.toTeamTechnology,
    surplusObjective twoOutputs idle.toTeamTechnology σ =
      surplusValue twoOutputs equalShares idle.toTeamTechnology := by
  obtain ⟨σ, hσ, h, -⟩ := ((robustMoralHazardInTeams twoOutputs idle equalShares).2.2.2.2.2.2.2
    _ idle.toTeamTechnology).2.2.2.2.1
  exact ⟨σ, hσ, h.symm⟩

end DomainsTest.Economics.RobustMoralHazardTeams
