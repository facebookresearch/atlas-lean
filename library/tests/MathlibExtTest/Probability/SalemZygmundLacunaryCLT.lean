/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SalemZygmundLacunaryCLT

/-!
# Tests for the lacunary sine central limit theorem
-/

open MathlibExt.Probability.ScottishBook161Wanted

-- Dyadic frequencies satisfy the ratio hypothesis with equality.
example : LacunaryCLT (fun k : ℕ => (2 : ℤ) ^ k) := by
  apply salemZygmundLacunaryCentralLimitTheorem
  · intro k
    positivity
  · refine ⟨2, by norm_num, fun k => ?_⟩
    push_cast
    rw [le_div_iff₀ (by positivity), pow_succ, mul_comm]
