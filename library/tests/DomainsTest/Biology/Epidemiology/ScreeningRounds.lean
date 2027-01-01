/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ScreeningRounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Periodic screening above the critical interval
-/

open Filter Real Rounds
open scoped Topology

private noncomputable def high : Input :=
  ⟨1, 1 / 4, 1 / 2, 1, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Prevalence starts above capacity, so the first coefficient is negative.
The mean still has the stated positive limit. -/
example : high.coeff 0 = -1 / 2 ∧
    Tendsto high.average atTop (𝓝 (1 / 4 * (log (1 / 2) + 1))) := by
  have h : high.star < high.τ := by
    norm_num [Input.star, Input.q, high, log_div]
    linarith [log_two_lt_d9]
  refine ⟨by norm_num [Input.coeff, high], ?_⟩
  have hq : high.q = 1 / 2 := by norm_num [Input.q, high]
  simpa only [hq, show high.K = 1 / 4 by rfl, show high.k * high.τ = 1 by
    norm_num [high], div_one] using (high.limit.2.2 h).2

/-- Screening removes cases at the jump, not at the end of the previous segment. -/
example (d : Input) (n : ℕ) : d.segment (n + 1) 0 < d.segment n d.τ := by
  rw [(d.limit.1.2 n).2.1]
  exact mul_lt_of_lt_one_left ((d.limit.1.2 n).2.2 _ ⟨d.hτ.le, le_rfl⟩).1
    (sub_lt_self _ (mul_pos d.hp.1 d.hs.1))
