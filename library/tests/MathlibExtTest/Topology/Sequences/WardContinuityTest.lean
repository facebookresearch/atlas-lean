/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import MathlibExt.Topology.Sequences.WardContinuity

/-! # Client tests for ward continuity along a filter -/

open Filter Set
open scoped Topology

private theorem wardContinuous_translate_on_interval (l : Filter ℕ) :
    WardContinuousAlong l (Icc 0 2) (fun x ↦ x + 1) :=
  WardContinuousAlong.of_uniformContinuousOn
    (uniformContinuous_id.add uniformContinuous_const).uniformContinuousOn

private theorem wardContinuous_composition_on_interval (l : Filter ℕ) :
    WardContinuousAlong l (Icc 0 1) (fun x ↦ (x + x) + 1) := by
  have hid : WardContinuousAlong l univ id := WardContinuousAlong.id
  have hdouble : WardContinuousAlong l (Icc 0 1) (fun x ↦ x + x) :=
    (hid.add hid).mono_set (subset_univ _)
  have hmap : MapsTo (fun x : ℝ ↦ x + x) (Icc 0 1) (Icc 0 2) := by
    intro x hx
    exact ⟨add_nonneg hx.1 hx.1, by linarith [hx.2]⟩
  exact (wardContinuous_translate_on_interval l).comp hdouble hmap

private theorem wardContinuous_eventually_identity_limit (l : Filter ℕ) :
    WardContinuousAlong l univ id := by
  let F (n : ℕ) : ℝ → ℝ := if n = 0 then id + id else id
  have hid : WardContinuousAlong l univ id := WardContinuousAlong.id
  apply WardContinuousAlong.of_tendstoUniformlyOn (F := F)
  · intro n
    by_cases hn : n = 0
    · simpa only [F, ite_eq_left hn] using hid.add hid
    · simpa only [F, ite_eq_right hn] using hid
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn x _
    have hn₀ : n ≠ 0 := Nat.ne_zero_of_lt hn
    simpa only [F, ite_eq_right hn₀, dist_self] using hε

private theorem wardContinuous_square_bot :
    WardContinuousAlong ⊥ univ (fun x ↦ x ^ 2) :=
  WardContinuousAlong.bot _ _

private theorem not_wardContinuous_square_atTop :
    ¬ WardContinuousAlong atTop univ (fun x ↦ x ^ 2) := by
  intro h
  have hsq (n : ℕ) : Real.sqrt ((n : ℝ) + 1) ^ 2 - Real.sqrt n ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), add_sub_cancel_left]
  have hinput :
      Tendsto (fun n : ℕ ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt n) atTop (𝓝 0) := by
    have hnonneg (n : ℕ) : 0 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt n :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n))
    have hbound (n : ℕ) :
        Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt n ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
      have hpos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [le_div_iff₀ hpos, Nat.cast_add, Nat.cast_one]
      nlinarith [hsq n, Real.sqrt_nonneg (n : ℝ)]
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hinv : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simp only [one_div]
      exact hsqrt.inv_tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv hnonneg hbound
  have hout : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, hsq] using
      h (fun n ↦ Real.sqrt n) (fun _ ↦ mem_univ _) hinput
  exact zero_ne_one (tendsto_nhds_unique hout tendsto_const_nhds)
