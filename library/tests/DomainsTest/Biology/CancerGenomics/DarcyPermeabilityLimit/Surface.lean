/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MeasureTheory Metric Set
open scoped ENNReal

variable {Ω : Set (E 3)} (hΩ : IsBoundedC3Domain Ω)

include hΩ in
example (s : Set (E 3)) : surfaceMeasure Ω s < ⊤ := by
  have := finite_surfaceMeasure hΩ
  exact measure_lt_top _ _

-- A common constant works for centers away from the frontier and at different scales.
include hΩ in
example : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z : E 3, surfaceMeasure Ω (ball z 1) ≤ C ∧
    surfaceMeasure Ω (ball z 2) ≤ C * 4 := by
  obtain ⟨C, hC, h⟩ := surfaceMeasure_ball_le hΩ
  refine ⟨C, hC, fun z => ⟨?_, ?_⟩⟩
  · simpa using h z 1 one_pos
  · simpa [show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] using h z 2 zero_lt_two

-- The maximum permitted translation scale is included, even for points on the frontier.
include hΩ in
example (x : E 3) (hx : x ∈ frontier Ω) : ∃ a : E 3, ∃ δ > 0, ∀ v ∈ ball a δ, x + v ∈ Ω := by
  obtain ⟨s, r, hr, hc, hd⟩ := exists_inward_cover hΩ
  obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp (hc (frontier_subset_closure hx))
  obtain ⟨a, δ, hδ, h⟩ := hd i hi
  have hb : x ∈ ball i.val (2 * r i) := ball_subset_ball (by linarith [hr i]) he
  exact ⟨a, δ, hδ, fun v hv => by
    simpa only [one_smul] using h x ⟨frontier_subset_closure hx, hb⟩ v hv 1 ⟨zero_lt_one, le_rfl⟩⟩
