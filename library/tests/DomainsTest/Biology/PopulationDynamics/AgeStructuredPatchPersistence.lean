/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.AgeStructuredPatchPersistence

open AgeStructuredPatch Real Set MeasureTheory Filter
open scoped Topology

example (a : ℝ) : survival a a = 1 := by simp [survival]

example : (∫ s : ℝ in Ioi 0, cohort (exp (-s)) s s) = 1 := by
  simpa [cohort, survival] using integral_exp_neg_Ioi_zero

example : ∃ b : BoundedContinuousFunction ℝ ℝ,
    ContinuousOn (fun p : ℝ × ℝ => density b p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      ¬ Tendsto (fun t : ℝ => ∫ a in Ioi (0 : ℝ), density b a t) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hpos, b, hinit, hb⟩ := infinite_lifespan_counterexample
  have hzero : b 0 = 1 := by
    rw [← (hb 0 le_rfl).1, hinit 0 le_rfl, neg_zero, exp_zero]
  refine ⟨b, (density_regular b hzero).1, fun h => hpos.not_ge ?_⟩
  apply le_of_tendsto_of_tendsto tendsto_const_nhds h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hb t ht).2.2.2

example : ¬ Tendsto (fun t : ℝ => ∫ s : ℝ in Ioi 0, cohort (exp (-s)) s (s + t))
    atTop (𝓝 0) := by
  intro h
  have hbound := le_of_tendsto_of_tendsto' tendsto_const_nhds (h.comp tendsto_natCast_atTop_atTop)
    (fun n : ℕ => (surviving_initial_mass (t := (n : ℝ)) (by positivity)).2)
  exact (by positivity : 0 < exp (-2) / 2).not_ge hbound
