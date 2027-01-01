/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.RollingCarpet

namespace DomainsTest.Biology.Ecology.RollingCarpet

open WantedExt.Biology.RollingCarpetWanted

open Filter Topology

variable {g : ℝ → ℝ → ℝ} {α μ μs : ℝ} (hg : IsSterileMaleReaction g α μ μs)

example : ∃ low high : ℝ, 0 < low ∧ low < high ∧
    (¬ ∃ f m, IsRollingCarpetWave g μs (-1) 1 low f m) ∧
    (∃ f m, IsRollingCarpetWave g μs (-1) 1 high f m) := by
  obtain ⟨p, hp, hcut, _, _⟩ := exists_criticalReleaseRate hg
  have hpos := hp (-1) (by norm_num) 1 zero_lt_one
  refine ⟨p (-1) 1 / 2, p (-1) 1 * 2, by linarith, by linarith, ?_, ?_⟩
  · exact (hcut (-1) (by norm_num) 1 zero_lt_one _ (by linarith)).2 (by linarith)
  · exact (hcut (-1) (by norm_num) 1 zero_lt_one _ (by linarith)).1 (by linarith)

example {M : ℝ} (hM : 0 < M) :
    ∀ᶠ L in 𝓝[Set.Ioi 0] (0 : ℝ), ¬ ∃ f m, IsRollingCarpetWave g μs (-1) L M f m := by
  obtain ⟨_, _, hcut, hwidth, _⟩ := exists_criticalReleaseRate hg
  filter_upwards [self_mem_nhdsWithin, tendsto_atTop.1 (hwidth (-1) (by norm_num)).1 (M + 1)]
    with L hL h
  exact (hcut (-1) (by norm_num) L hL M hM).2 (by linarith)

example :
    ∃ low high : ℝ, 0 < low ∧ low < high ∧ ∀ᶠ L in atTop,
      (¬ ∃ f m, IsRollingCarpetWave g μs (-1) L low f m) ∧
      (∃ f m, IsRollingCarpetWave g μs (-1) L high f m) := by
  obtain ⟨_, _, hcut, hwidth, _⟩ := exists_criticalReleaseRate hg
  obtain ⟨r, hr, hlim⟩ := (hwidth (-1) (by norm_num)).2
  refine ⟨r / 2, 2 * r, by linarith, by linarith, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 hlim).1 (r / 2) (by linarith),
    (tendsto_order.1 hlim).2 (2 * r) (by linarith)] with L hL hlo hhi
  exact ⟨(hcut (-1) (by norm_num) L hL _ (by linarith)).2 hlo,
    (hcut (-1) (by norm_num) L hL _ (by linarith)).1 hhi⟩

example {M : ℝ} (hM : 0 < M) :
    ∀ᶠ c in atBot, ¬ ∃ f m, IsRollingCarpetWave g μs c 1 M f m := by
  obtain ⟨_, _, hcut, _, hspeed⟩ := exists_criticalReleaseRate hg
  filter_upwards [eventually_le_atBot (0 : ℝ), tendsto_atTop.1 (hspeed 1 zero_lt_one) (M + 1)]
    with c hc h
  exact (hcut c hc 1 zero_lt_one M hM).2 (by linarith)

end DomainsTest.Biology.Ecology.RollingCarpet
