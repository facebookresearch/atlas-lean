/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Renewal.AgeExcess
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-! # Renewal age and excess with gaps of two and three -/

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess
open scoped Topology

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
local notation "ν" => bernoulliMeasure true false half
local notation "P" => Measure.infinitePi (fun _ : ℕ ↦ ν)

private lemma coord (i : ℕ) : HasLaw (Function.eval i) ν P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw

private def gap (b : Bool) : ℝ := if b then 3 else 2

private lemma gap_pos (b : Bool) : 0 < gap b := by cases b <;> norm_num [gap]

private noncomputable def p : RenewalProcess P where
  gap i ω := gap (ω i)
  measurable_gap i := (measurable_of_countable gap).comp (measurable_pi_apply i)
  gap_nonneg _ _ := (gap_pos _).le
  indep_gap := iIndepFun_infinitePi (X := fun _ ↦ gap) (fun _ ↦ measurable_of_countable _)
  identDistrib_gap i := ((coord i).identDistrib (coord 0)).comp (measurable_of_countable gap)
  measure_gap_pos := by simp [gap_pos]

-- The path starts with a gap of two followed by gaps of three.
private def path (i : ℕ) : Bool := decide (i ≠ 0)

example : p.age path 0 = 0 ∧ p.excessLife path 0 = 2 := by
  have h := p.age_excessLife_at_arrivalTime path (fun _ ↦ gap_pos _) 0
  exact ⟨h.2.1, h.2.2.1⟩

example : Tendsto (p.age path) (𝓝[<] 2) (𝓝 2) ∧
    Tendsto (p.excessLife path) (𝓝[<] 2) (𝓝 0) ∧
    Tendsto (p.coveringLength path) (𝓝[<] 2) (𝓝 2) := by
  simpa [arrivalTime_succ, p, path, gap] using
    p.tendsto_age_excessLife_left path (fun _ ↦ gap_pos _) 0

example : count p.gap 2 path = 1 ∧ p.age path 2 = 0 ∧
    p.excessLife path 2 = 3 ∧ p.coveringLength path 2 = 3 := by
  simpa [arrivalTime_succ, p, path, gap] using
    p.age_excessLife_at_arrivalTime path (fun _ ↦ gap_pos _) (0 + 1)

example : p.age path 3 = 1 ∧ p.excessLife path 3 = 2 ∧ p.coveringLength path 3 = 3 := by
  have h := p.age_excessLife_of_mem_Ico path (i := 0 + 1) (t := 3)
    (by norm_num [Set.mem_Ico, arrivalTime_succ, p, path, gap])
  norm_num [arrivalTime_succ, p, path, gap] at h ⊢
  exact h.2

example : ∀ᵐ ω ∂P, IsCadlag (p.age ω) ∧ IsCadlag (p.excessLife ω) ∧
    IsCadlag (p.coveringLength ω) := by
  have hi := (coord 0).integrable_comp (integrable_bernoulliMeasure _ _ _ gap)
  have h := p.ae_age_excessLife (ae_of_all _ fun _ ↦ gap_pos _)
    (p.isPositiveRecurrent_iff_integrable.mpr hi)
  filter_upwards [h] with ω hω using hω.2.2.2.2
