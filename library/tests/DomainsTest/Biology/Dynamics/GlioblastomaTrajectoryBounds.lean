/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.GlioblastomaTrajectoryBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound
open Domains.Biology.Ecology.ConsumerResourceInvasion (IsLocallyAsymptoticallyStableOn)
open Set Filter Topology

private noncomputable def params : Parameters :=
  ⟨1, 1, 20, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

-- The bound (1,3,2) gives β = 2/39, just above the threshold 1/20.
example {u : ℝ → State} (hu : Solution params u) (h0 : Positive (u 0))
    (hb : BoundedBy u ![1, 3, 2]) :
    IsLocallyAsymptoticallyStableOn params.rhs univ ![0, 1, 0] ∧
    Tendsto u atTop (𝓝 ![0, 1, 0]) ∧
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ t, 0 ≤ t → u t 0 ≤ A * Real.exp (-c * t) := by
  obtain ⟨_, _, _, _, all⟩ := convergence params
  have hpos : Positive ![1, 3, 2] := by intro i; fin_cases i <;> norm_num
  have h : params.lam < params.η * params.beta ![1, 3, 2] := by
    norm_num [Parameters.beta, params]
  obtain ⟨hlim, hC, hdec, _, _, hstable⟩ := ((all _ hpos).1 u hu h0 hb).2 h
  have hroot : Root params 1 := by norm_num [Root, params]
  have he := hu.tendsto_of_tumor h0 hb hroot hC
  rw [tendsto_nhds_unique hlim he] at hstable
  exact ⟨hstable, he, hdec⟩

-- Common bounds suffice for a family, without a single prefactor for all its trajectories.
example (P : Parameters) (S : Set State) (b : State) (hb : Positive b)
    (h : P.lam < P.η * P.beta b)
    (hS : ∀ u, Solution P u → Positive (u 0) → u 0 ∈ S → BoundedBy u b) :
    ∃ s, Root P s ∧ ∀ u, Solution P u → Positive (u 0) → u 0 ∈ S →
      Tendsto u atTop (𝓝 (equilibrium s)) := by
  obtain ⟨s, hs, _, _, all⟩ := convergence P
  exact ⟨s, hs, (all b hb).2 S hS h⟩
