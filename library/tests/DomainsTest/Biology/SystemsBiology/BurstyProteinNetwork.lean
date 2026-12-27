/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.BurstyProteinNetwork

/-! # Checks for repression and the one-gene balance equation -/

open Biology ProbabilityTheory

example (N : BurstyProteinNetwork 2) (x : Fin 2 → ℝ) (h : N.θ 0 1 < 0) :
    deriv (fun z => N.burstRate (Function.update x 1 z) 0) (x 1) < 0 := by
  obtain ⟨s, hs, hd⟩ := N.hasDerivAt_burstRate x 0 1
  rw [hd.deriv]
  exact mul_neg_of_pos_of_neg hs h

private noncomputable def single : BurstyProteinNetwork 1 where
  β := fun _ => 0
  θ := fun _ _ => 0
  k₀ := fun _ => 1
  k₁ := fun _ => 3
  c := fun _ => 5
  d := fun _ => 4
  basal_pos := by intro; norm_num
  rate_lt := by intro; norm_num
  sizeRate_pos := by intro; norm_num
  decay_pos := by intro; norm_num

example : single.drift (fun _ => 1 / 10) = 0 := by
  rw [single.drift_eq_zero_iff]
  intro i
  norm_num [BurstyProteinNetwork.burstRate_eq, single]

-- Shape below one: the density is unbounded near the left endpoint.
example (x : Fin 1 → ℝ) (hx : 0 < x 0) :
    single.masterOperator (fun y => gammaPDFReal (1 / 2) 5 (y 0)) x = 0 := by
  have h := single.masterOperator_gamma rfl x hx
  norm_num [BurstyProteinNetwork.burstRate_eq, single] at h
  exact h
