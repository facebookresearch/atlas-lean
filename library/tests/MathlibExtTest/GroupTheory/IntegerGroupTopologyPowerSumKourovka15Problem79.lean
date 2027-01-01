/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.IntegerGroupTopologyPowerSumKourovka15Problem79
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Consequences of convergence of the sum of powers

The witness gives continuity of translation and distinct limits for translated sequences.
-/

open Filter
open MathlibExt.GroupTheory.IntegerGroupTopologyPowerSumKourovka15Problem79Wanted

example :
    ∃ t : TopologicalSpace ℤ, letI := t
      Tendsto (fun n : ℕ ↦ 1 + ((2 : ℤ) ^ n + 3 ^ n)) atTop (nhds 1) ∧
      ¬ Tendsto (fun n : ℕ ↦ 1 + ((2 : ℤ) ^ n + 3 ^ n)) atTop (nhds 0) := by
  obtain ⟨t, ht, hT2, hsum⟩ := integerGroupTopologyPowSumTendstoZero_holds
  let := t
  let := ht
  let := hT2
  have hshift : Tendsto (fun n : ℕ ↦ 1 + ((2 : ℤ) ^ n + 3 ^ n)) atTop (nhds 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℤ))).add hsum
  refine ⟨t, hshift, fun hzero ↦ ?_⟩
  exact one_ne_zero (tendsto_nhds_unique hshift hzero)
