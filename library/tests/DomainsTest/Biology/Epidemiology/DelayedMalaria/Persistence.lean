/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.DelayedMalaria.Persistence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Weak persistence with a history on the boundary of the state space -/

open Filter Set Domains.Biology.Epidemiology.DelayedMalaria
open Domains.Biology.Epidemiology.DelayedMalaria.Parameters

private noncomputable def model (τ : ℝ) (hτ : 0 ≤ τ) : Parameters where
  b := 1
  a := 1
  m := 1
  n := 1
  c := 4
  k := 1
  τ := τ
  hb := zero_lt_one
  ha := zero_lt_one
  hm := zero_lt_one
  hn := zero_lt_one
  hc := by norm_num
  hk := zero_lt_one
  hτ := hτ

/-- The zero-delay case has the prescribed endemic count. -/
example : (model 0 le_rfl).endemic 1 = 3 / 5 := by
  norm_num [endemic, X, H, model]

/-- For every lag, a history with no infected vectors and all hosts infected has an
admissible continuation with all four upper limits strictly positive. -/
example (τ : ℝ) (hτ : 0 ≤ τ) : ∃ x, (model τ hτ).Solution (fun _ => ![0, 1, 1, 0]) x ∧
    ∀ i, 0 < limsup (fun t => x t i) atTop := by
  have hh : (model τ hτ).History (fun _ => ![0, 1, 1, 0]) := by
    refine ⟨continuousOn_const, fun _ _ => ⟨?_, by norm_num [total]⟩⟩
    intro i
    fin_cases i <;> norm_num
  obtain ⟨x, hx⟩ := (exists_unique_solution hh).1
  have hr : 1 < (model τ hτ).R₀ := by
    rw [R₀, Real.lt_sqrt zero_le_one]
    norm_num [model]
  exact ⟨x, hx, ((weak_persistence hr).2.2.2 _ _ hx zero_lt_one).2⟩
