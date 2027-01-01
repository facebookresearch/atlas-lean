/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.DRFSharingIncentive
import Mathlib.Tactic.NormNum

/-! # Sharing incentives with zero loads and tied dominant resources -/

namespace MathlibExtTest.GameTheory.FairDivision.DRFSharingIncentiveTests

open Finset MathlibExt.GameTheory.FairDivision.Leontief

-- Both users demand resource 0. Only the second demands resource 1, tied for its
-- largest demand. Nobody demands resource 2.
private def sparse : TaskDemands Bool (Fin 3) where
  demand i r := if r = 0 ∨ (i = true ∧ r = 1) then 2 else 0
  demand_nonneg _ _ := by split <;> norm_num
  demand_ne_zero _ h := by simpa using congrFun h 0

private theorem common (i : Bool) : sparse.normalized i 0 = 1 := by
  apply ((sparse.normalized_spec i).2.1 0).mpr
  intro r
  simp [sparse]
  split <;> norm_num

example : 2 ∉ DRF.demanded sparse (DRF.state sparse 0) := by
  rw [DRF.mem_demanded]
  norm_num [DRF.load, TaskDemands.normalized, sparse]

example (i : Bool) : (drf sparse).share i 0 = 1 / 2 := by
  simpa using (drf_sharing_incentive sparse).2 0 common i

-- Each user now demands only their own resource.
private def separate : TaskDemands Bool Bool where
  demand i r := if i = r then 1 else 0
  demand_nonneg _ _ := by split <;> norm_num
  demand_ne_zero i h := by simpa using congrFun h i

example (i : Bool) :
    1 / 2 ≤ univ.sup' univ_nonempty ((drf separate).share i) ∧
      separate.utility i (fun _ => 1 / 2) ≤ separate.utility i ((drf separate).share i) := by
  simpa using (drf_sharing_incentive separate).1 i

example : (drf : AllocationMechanism Bool (Fin 3)).SharingIncentive :=
  fun D i => ((drf_sharing_incentive D).1 i).2

end MathlibExtTest.GameTheory.FairDivision.DRFSharingIncentiveTests
