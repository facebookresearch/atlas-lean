/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.PunctureCutoff

/-! # A closed singular interval and an unbounded punctured function -/

open Filter Function Set Topology

namespace PunctureCutoffTest

private noncomputable def jump (x : ℝ) : ℝ := if x ∈ Icc (0 : ℝ) 1 then 11 else 3

-- A whole closed interval, not just one point, can be erased while leaving both outer
-- boundary values unchanged.
example : ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g 0 (Icc 0 1) ∧ g (-1) = 3 ∧ g 2 = 3 := by
  have hc : ContinuousOn jump ((univ : Set ℝ) \ Icc 0 1) := by
    apply (continuousOn_const (c := (3 : ℝ))).congr
    intro x hx
    simp [jump, hx.2]
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := by
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨g, hg, he, _, V, _, hZ, hv⟩ :=
    exists_continuousOn_cutoff_of_closed isClosed_Icc isOpen_Ioo hsub hc
  refine ⟨g, continuousOn_univ.mp hg, hv.mono hZ, ?_, ?_⟩
  · have hh := he (show (-1 : ℝ) ∈ (Ioo (-1) 2)ᶜ by norm_num [mem_Ioo])
    norm_num [jump, mem_Icc] at hh
    exact hh
  · have hh := he (show (2 : ℝ) ∈ (Ioo (-1) 2)ᶜ by norm_num [mem_Ioo])
    simpa [jump, mem_Icc] using hh

-- No boundedness near zero is available. Agreement includes the cutoff endpoints, not
-- only points strictly outside the cutoff, and domination forces the value at zero.
example : ∃ g : ℝ → ℝ, ContinuousOn g (Icc (-1) 1) ∧
    g (-1 / 4) = -4 ∧ g (1 / 4) = 4 ∧ g 0 = 0 := by
  have hc : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc (-1) 1 \ {0}) :=
    continuousOn_id.inv₀ (fun _ hx ↦ hx.2)
  obtain ⟨g, hg, he, hd⟩ := exists_continuousOn_interval_eq_away_abs_le hc
    (ε := 1 / 4) (by norm_num [mem_Ioo])
  have hl := he (show (-1 / 4 : ℝ) ∈ Icc (-1) (-(1 / 4)) ∪ Icc (1 / 4) 1 by norm_num [mem_Icc])
  have hr := he (show (1 / 4 : ℝ) ∈ Icc (-1) (-(1 / 4)) ∪ Icc (1 / 4) 1 by norm_num [mem_Icc])
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · norm_num at hl ⊢; exact hl.symm
  · norm_num at hr; exact hr.symm
  · simpa using hd 0 (by norm_num [mem_Icc])

-- The same sequence of cutoffs is eventually exact at two distinct nonzero points.
example : ∃ g : ℕ → ℝ → ℝ, (∀ n, g n 0 = 0) ∧
    ∀ᶠ n in atTop, g n (1 / 8) = 8 ∧ g n (-1 / 8) = -8 := by
  have hc : ContinuousOn (fun x : ℝ ↦ x⁻¹) ((univ : Set ℝ) \ {0}) :=
    continuousOn_id.inv₀ (fun _ hx ↦ hx.2)
  obtain ⟨g, _, _, hz, he⟩ := exists_continuousOn_cutoffs_eventually_eq_off_point hc
  refine ⟨g, hz, ?_⟩
  filter_upwards [he (1 / 8) (by norm_num), he (-1 / 8) (by norm_num)] with n h₁ h₂
  constructor <;> norm_num at * <;> assumption

end PunctureCutoffTest
