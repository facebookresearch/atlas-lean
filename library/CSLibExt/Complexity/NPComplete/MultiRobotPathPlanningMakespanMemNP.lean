/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespanDefs
import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Diameter
import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Verifier

/-!
# MULTI-ROBOT PATH PLANNING with bounded makespan belongs to NP

The deadline is binary. A polynomial bound on the number of slides needed to connect any two
reachable arrangements gives a short schedule even if the deadline is very large. For a short
deadline the certificate can record the original parallel steps, including trains of robots.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan

open MetaMathlibExt BitstringEncoding

/-- **MULTI-ROBOT PATH PLANNING with bounded makespan belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiRobotPathPlanningMakespan_mem_NP :
    multiRobotPathPlanningMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨P, hc⟩ := complete
  obtain ⟨V, hp, hv⟩ := verifier
  refine ⟨P, V, hp, fun x => ?_⟩
  cases hx : bitDecode (α := MultiRobotPathPlanningMakespanInstance) x with
  | none => simp [multiRobotPathPlanningMakespanDec, hx, hv]
  | some i =>
    simp only [multiRobotPathPlanningMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hy⟩
      obtain ⟨c, hl, ha⟩ := hc hx hw (shortPlan_of_feasible component_bound hy)
      exact ⟨bitEncode c, hl, (hv _ _).mpr ⟨i, c, hx, bitDecode_bitEncode c, ha⟩⟩
    · rintro ⟨w, _, hw⟩
      obtain ⟨j, c, hj, _, ha⟩ := (hv _ _).mp hw
      rw [hx] at hj
      exact Option.some.inj hj ▸ sound ha

end MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan
