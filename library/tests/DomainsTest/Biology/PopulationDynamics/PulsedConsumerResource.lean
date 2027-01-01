/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.PulsedConsumerResource
import Mathlib.Tactic.NormNum

/-! # A consumer pulse from reciprocal initial density -/

open Domains.Biology.PopulationDynamics.PulsedConsumerResource Filter Topology

private noncomputable def model : Parameters where
  δp := 1 / 2
  δn := 1 / 2
  γp := 1
  γn := 1
  σ := 1
  R := 1
  hp := by norm_num
  hn := by norm_num
  γp_pos := zero_lt_one
  γn_pos := zero_lt_one
  σ_pos := zero_lt_one
  R_pos := zero_lt_one

/-- Starting on the defense threshold, the resource eventually takes a strictly upward step
for each sufficiently small positive `ε`. -/
example : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ M : ℕ, 1 ≤ M ∧
    (model.step^[M] (1 / ε, 1)).2 < (model.step^[M + 1] (1 / ε, 1)).2 := by
  have h := model.first_rebound (by norm_num [model]) (fun ε => (1 / ε, 1))
    (A := 1) (B := 1) zero_lt_one zero_lt_one (by simp)
  obtain ⟨_, _, _, _, _, _, _, _, ht⟩ := h.2
  filter_upwards [ht] with ε hε
  obtain ⟨M, hM, _, hstep, _⟩ := hε
  exact ⟨M, hM, hstep⟩

/-- The response decreases strictly starting at the threshold itself. -/
example : model.consumerFactor 2 < model.consumerFactor 1 :=
  model.consumerFactor_lt zero_lt_one (by norm_num [model]) one_lt_two
