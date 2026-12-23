/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Matching.AirlineUpgrade

/-! # Tests for the airline upgrade policy -/

namespace DomainsTest.Economics.Matching.AirlineUpgrade

open Domains.Economics.Matching.AirlineUpgrade
open MathlibExt.GameTheory.Matching.SlotSpecificPriorities

-- The second slot ranks cash first, even though the first slot takes it whenever offered.
example : (priority () 1).lt (some ⟨0, rfl⟩) (some ⟨1, rfl⟩) := by decide

-- The lower-status customer can upgrade with miles when travelling alone.
example : policy.choose {2} = {2} := by
  simp only [policy]
  rw [eq_comm, ← isBranchChoice_iff]
  refine ⟨![none, some ⟨2, rfl⟩], ?_, by decide⟩
  unfold IsSlotChoice
  decide

-- Two offers by the same customer do not fill both slots.
example : policy.choose {0, 1} = {0} := by
  simp only [policy]
  rw [eq_comm, ← isBranchChoice_iff]
  refine ⟨![some ⟨0, rfl⟩, none], ?_, by decide⟩
  unfold IsSlotChoice
  decide

end DomainsTest.Economics.Matching.AirlineUpgrade
