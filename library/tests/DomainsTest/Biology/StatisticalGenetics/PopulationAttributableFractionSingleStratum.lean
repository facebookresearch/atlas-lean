/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PopulationAttributableFractionSingleStratum
import Mathlib.Tactic.NormNum

open Domains.Biology.StatisticalGenetics.PopulationAttributableFraction
open WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted
open Filter
open scoped Topology

-- No exposure: the bound is an equality. Cancelling case prevalence here would be invalid.
example :
    let paf := causalPAF (fun _ : Unit ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1 / 4) (fun _ ↦ 2 * (1 / 4))
    let pc := casePrevalence (fun _ : Unit ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1 / 4) (fun _ ↦ 2 * (1 / 4))
    pc = 0 ∧ paf = pc ∧ paf / pc ≠ (2 - 1) / 2 := by
  intro paf pc
  obtain ⟨_, _, hc, _, _, hb, _⟩ := causalPAF_singleStratum (p := 0) (r₀ := 1 / 4) (R := 2)
    le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hz : pc = 0 := by simpa only [zero_mul, zero_div] using hc
  exact ⟨hz, (hb (by norm_num)).2.2.mpr hz, by norm_num [hz]⟩

-- Universal exposure: there is no observed unexposed group, and all cases are exposed.
example :
    let paf := causalPAF (fun _ : Unit ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 4) (fun _ ↦ 3 / 4)
    let pc := casePrevalence (fun _ : Unit ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 4) (fun _ ↦ 3 / 4)
    pc = 1 ∧ paf = 2 / 3 := by
  obtain ⟨_, hL, hc, _⟩ := causalPAF_singleStratum (p := 1) (r₀ := 1 / 4) (R := 3)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  norm_num [levin] at hL hc
  exact ⟨hc, hL⟩

-- A protective exposure gives a negative fraction, not a truncated difference.
example :
    causalPAF (fun _ : Unit ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4) = -1 / 3 ∧
      casePrevalence (fun _ : Unit ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4) = 1 / 3 := by
  norm_num [causalPAF, casePrevalence, observedRisk]

-- For positive prevalence the limit concerns the quotient of the two varying quantities.
example :
    Tendsto (fun x : ℝ ↦
      causalPAF (fun _ : Unit ↦ 1) (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 4) (fun _ ↦ x * (1 / 4)) /
        casePrevalence (fun _ : Unit ↦ 1) (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 4) (fun _ ↦ x * (1 / 4)))
      atTop (𝓝 1) := by
  obtain ⟨_, _, _, _, hpos, _, hratio⟩ := causalPAF_singleStratum (p := 1 / 3) (r₀ := 1 / 4)
    (R := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (hratio (hpos.mpr (by norm_num))).2.2
