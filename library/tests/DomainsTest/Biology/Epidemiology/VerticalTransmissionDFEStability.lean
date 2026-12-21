/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.VerticalTransmissionDFEStability
import Mathlib.Tactic.NormNum

/-!
# Tests for global stability of the disease-free equilibrium
-/

open Filter Topology
open Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination
open WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted

private def critical : Params := ⟨1, 4, 0, 1, 0, 0, 0, 1, 1, 0, 0⟩

private lemma admissible : critical.IsAdmissible := by constructor <;> norm_num [critical]

private lemma threshold : R0 critical = 1 := by norm_num [R0, RE, RI, RL, critical]

-- Start at the threshold with infection present and S = 3/4 above S₀ = 1/2.
private noncomputable def initial : State := Sum.elim (Sum.elim ![0] ![1 / 4, 0]) ![3 / 4, 0]

example : S0 critical < initial (.inr 0) := by norm_num [S0, critical, initial]

example : ∃ x : ℝ → State, x 0 = initial ∧ IsSolution critical x ∧
    Tendsto x atTop (𝓝 (dfe critical)) := by
  have h : initial ∈ feasible := by
    constructor
    · norm_num [initial, Sum.forall, Fin.forall_fin_two]
    · norm_num [initial, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  obtain ⟨x, h₀, hx⟩ := exists_isSolution admissible h
  exact ⟨x, h₀, hx, (dfe_globallyStable admissible threshold.le).2 x hx (h₀ ▸ h)⟩

-- The stability radius is uniform in the solution, including when horizontal transmission
-- is absent, vertical transmission is maximal and all progressions enter the mild class.
example : let p : Params := ⟨1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0⟩
    ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      ‖x 0 - dfe p‖ < δ → ∀ t, 0 ≤ t → ‖x t - dfe p‖ < 1 / 10 := by
  intro p
  have hp : p.IsAdmissible := by constructor <;> norm_num [p]
  exact (dfe_globallyStable hp (by norm_num [p, R0, RE, RI, RL])).1 _ (by norm_num)
