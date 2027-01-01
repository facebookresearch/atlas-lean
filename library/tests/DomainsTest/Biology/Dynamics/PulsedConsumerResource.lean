/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PulsedConsumerResource
import Mathlib.Tactic.NormNum

/-! # An expanding pulse and the extinction equilibrium -/

open Domains.Biology.Dynamics.Pulse Set

-- Recruitment is below replacement, yet consumers can grow in one step.
private noncomputable def exampleData : Data where
  dp := 1 / 2
  dn := 1 / 2
  gp := 2
  gn := 1
  σ := 1
  R := 1 / 4
  rates := by norm_num

example : 1 < (map exampleData (1, 1)).1 ∧
    ∃ K, IsCompact K ∧ IsConnected K ∧ map exampleData '' K = K ∧ attracts exampleData K := by
  obtain ⟨K, _, hK⟩ := (globalAttractor exampleData).2
  exact ⟨by norm_num [map, exampleData], K, hK⟩

-- Global attraction includes initial populations on the boundary.
example (a : Data) : ∃ K, IsConnected K ∧ attracts a K ∧ (0, 0) ∈ K := by
  obtain ⟨K, _, _, hc, _, ha⟩ := (globalAttractor a).2
  refine ⟨K, hc, ha, ?_⟩
  by_contra h
  have hs : K ⊆ ({(0, 0)} : Set (ℝ × ℝ))ᶜ := by simpa using h
  obtain ⟨m, hm⟩ := (ha {(0, 0)} (singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩)
    Bornology.isBounded_singleton _ isClosed_singleton.isOpen_compl hs).exists
  have fixed : map a (0, 0) = (0, 0) := by simp [map]
  exact hm ⟨(0, 0), rfl, Function.iterate_fixed fixed m⟩ rfl
