/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ScaledLatencyEfficiency
import Mathlib.Tactic

open MathlibExt.GameTheory.SelfishRouting

-- At doubled speed, the variable edge feels both the halved load and the halved latency.
example : (pigou.atSpeed 2).cost pigouWardrop = 1/4 := by
  rw [(pigou.atSpeed_flow_iff (by norm_num : (0:ℝ) < 2) (fun _ => 1) pigouWardrop).2]
  simp only [RoutingInstance.cost, pigou_edgeFlow, Fin.sum_univ_two]
  norm_num [pigou, pigouWardrop]

private noncomputable def half : Fin 2 → ℝ := fun _ => 1/2

-- Different routes need not get the same multiplicative change in their latency.
example : (pigou.atSpeed 2).pathLatency half 0 = 1/2 ∧
    (pigou.atSpeed 2).pathLatency half 1 = 1/8 := by
  have h (e : Fin 2) : (pigou.atSpeed 2).edgeFlow half e = half e := pigou_edgeFlow half e
  simp only [RoutingInstance.pathLatency, h]
  norm_num [RoutingInstance.atSpeed, pigou, half]
