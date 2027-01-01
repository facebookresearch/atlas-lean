/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.MutualChoice
import Mathlib.Tactic.NormNum

/-! # Endpoint preferences and a two-person Moran step -/

open Domains.Biology.Dynamics.MutualChoice MeasureTheory

private noncomputable def same : Person 2 := (0, 1)
private noncomputable def other : Person 2 := (1, 0)

-- Mutual acceptance is needed even when one partner requests a different label.
example : interaction same other = 0 := by
  rw [(matching (n := 2) same other 3 7).1]
  norm_num [same, other]

example : expect same same 3 7 = 3 := by
  rw [(matching (n := 2) same same 3 7).2.1]
  norm_num [same]

example : expect (0, 0) other 3 7 = 7 := by
  rw [(matching (n := 2) (0, 0) other 3 7).2.1]
  norm_num [other]

-- A single fair request would give probability 1/2, not 1/4.
example :
    let x : Person 2 := (0, ⟨1 / 2, by norm_num, by norm_num⟩)
    interaction x x = 1 / 4 := by
  intro x
  rw [(matching (n := 1) x x 3 7).1]
  norm_num [x]

private noncomputable def mutations : Mutations 2 where
  u := ⟨1 / 100, by norm_num, by norm_num⟩
  v := ⟨1 / 200, by norm_num, by norm_num⟩
  bound := by norm_num
  change _ := (Measure.dirac 0).toProbabilityMeasure
  label _ := (Measure.dirac 1).toProbabilityMeasure

example : IsProbabilityMeasure (next (fun i : Fin 2 => if i = 0 then same else other) 3 7 1
    mutations) := by
  exact ⟨((matching same other 3 7).2.2.2 _ 1 mutations (by decide : 0 < 2)).2⟩
