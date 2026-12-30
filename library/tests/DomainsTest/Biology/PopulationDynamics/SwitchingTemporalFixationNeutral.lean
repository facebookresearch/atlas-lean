/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.SwitchingTemporalFixationNeutral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Checks for neutral fixation on switching networks -/

open Finset Matrix SwitchingTemporalFixation
open Domains.Biology.Ecology.BdDbMoran
open Domains.Biology.Ecology.DeathBirthMoran (fitness replace)

namespace SwitchingTemporalFixationNeutralTest

-- The edge `{0, 1}` with a loop at `2`, and the edge `{1, 2}` with a loop at `0`.
private def left : Network (Fin 3) where
  weight := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  nonneg i j := by fin_cases i <;> fin_cases j <;> simp
  symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  strength_pos i := by fin_cases i <;> simp [Fin.sum_univ_three]

private def right : Network (Fin 3) where
  weight := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  nonneg i j := by fin_cases i <;> fin_cases j <;> simp
  symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  strength_pos i := by fin_cases i <;> simp [Fin.sum_univ_three]

private theorem jointlyConnected_left_right : JointlyConnected left right := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨1, fun w => ?_⟩
  fin_cases w
  · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.fromRel_adj, left, right])
  · rfl
  · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.fromRel_adj, left, right])

-- Neither network is connected, but their union is a path.
example {t : ℕ} (ht : 1 ≤ t) : fixation left right 1 t = 1 / 3 := by
  simpa using (neutral_fixation_periodic_and_markov left right jointlyConnected_left_right).1 t ht

example {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (b : Bool) :
    (∑ v, markovFixationFrom left right 1 p b {v}) / 3 = 1 / 3 := by
  simpa using
    (neutral_fixation_periodic_and_markov left right jointlyConnected_left_right).2 p hp b

-- The first network may also be chosen at random.
example {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (A B : Network V)
    (hc : JointlyConnected A B) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    markovUniformFixation A B 1 p = 1 / Fintype.card V := by
  have h := (neutral_fixation_periodic_and_markov A B hc).2 p hp
  rw [markovUniformFixation, sum_add_distrib, add_div, mul_comm, ← div_div, ← div_div, h, h]
  ring

-- A network of loops never changes the types. If it is never replaced (`p = 0`), a single mutant
-- among two individuals cannot take over, whatever the other network is.
private def loops : Network (Fin 2) where
  weight := 1
  nonneg i j := by fin_cases i <;> fin_cases j <;> simp
  symm := isSymm_one
  strength_pos i := by simp [Matrix.one_apply]

example (B : Network (Fin 2)) (v : Fin 2) : markovFixationFrom loops B 1 0 false {v} = 0 := by
  have hstep (f : Bool → Finset (Fin 2) → ℝ) (S : Finset (Fin 2)) :
      markovStep loops B 1 0 f false S = f false S := by
    have hS (u : Fin 2) : replace S u u = S := by by_cases h : u ∈ S <;> simp [replace, h]
    simp [markovStep, bdMatrix, sum_replacementMatrix_mul, bdWeight, fitness, loops,
      Matrix.one_apply, hS]
  have h (n : ℕ) :
      (markovStep loops B 1 0)^[n] (fun _ T => if T = univ then 1 else 0) false {v} = 0 := by
    induction n with
    | zero =>
      have hv : ({v} : Finset (Fin 2)) ≠ univ := by fin_cases v <;> decide
      simp [hv]
    | succ n ih => rw [Function.iterate_succ_apply', hstep, ih]
  simp only [markovFixationFrom, h]
  exact tendsto_const_nhds.limUnder_eq

end SwitchingTemporalFixationNeutralTest
