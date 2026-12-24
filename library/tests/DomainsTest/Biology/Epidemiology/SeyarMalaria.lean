/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.SeyarMalaria
import Batteries.Tactic.Lint
import Mathlib.Tactic.NormNum

/-!
# Tests for the SEYAR malaria model
-/

open Domains.Biology.Epidemiology.SeyarMalaria
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

noncomputable section

-- A boundary case with no symptomatic transmission and half the progressions asymptomatic.
private def sample : Parameters where
  ΩH := 1
  ΩM := 8
  ξH := 1
  ξM := 1
  σ := 1
  γ := 1
  τ := 1
  δ := 0
  rateYR := 0
  rateAR := 0
  rateRS := 0
  βM := 1
  βY := 0
  βA := 1
  low := 1 / 2
  high := 3 / 4
  ε₀ := 0
  hΩH := by norm_num
  hΩM := by norm_num
  hξH := by norm_num
  hξM := by norm_num
  hσ := by norm_num
  hγ := by norm_num
  hτ := by norm_num
  hδ := by norm_num
  hYR := by norm_num
  hAR := by norm_num
  hRS := by norm_num
  hβM := by norm_num
  hβY := by norm_num
  hβA := by norm_num
  hlow := by norm_num
  hgap := by norm_num
  hhigh := by norm_num
  hε := by norm_num
  hbound := Real.log_nonneg (by norm_num)

example : R0 (infectionMatrix sample) (transitionMatrix sample) = 1 := by
  rw [reproductionNumber_eq]
  norm_num [sample, immunity]

example :
    let q := { sample with βA := 0, hβA := ⟨le_rfl, zero_le_one⟩ }
    R0 (infectionMatrix q) (transitionMatrix q) = 0 := by
  intro q
  rw [reproductionNumber_eq]
  norm_num [q, sample]

example : vectorField sample ![1, 0, 0, 1, 0, 8, 0, 0] 6 = 4 := by
  norm_num [vectorField, sample]

#print axioms Domains.Biology.Epidemiology.SeyarMalaria.immunity_ivp
#print axioms Domains.Biology.Epidemiology.SeyarMalaria.immunity_bounds
#print axioms Domains.Biology.Epidemiology.SeyarMalaria.vectorField_diseaseFree
#print axioms Domains.Biology.Epidemiology.SeyarMalaria.infected_linearisation
#print axioms Domains.Biology.Epidemiology.SeyarMalaria.infected_thresholds
#print axioms Domains.Biology.Epidemiology.SeyarMalaria.nextGenerationMatrix_eq
#print axioms Domains.Biology.Epidemiology.SeyarMalaria.reproductionNumber_eq
#print axioms Domains.Biology.Epidemiology.SeyarMalaria.withoutAsymptomatic_le
#lint only unusedArguments in Domains.Biology.Epidemiology.SeyarMalaria
