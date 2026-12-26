/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SimpleGroupUnboundedCommutatorLengthKourovka14Problem13SimpleGroupUnboundedCommutatorLengthHolds

namespace MathlibExtTest.GroupTheory.SimpleGroupUnboundedCommutatorLengthKourovka14Problem13SimpleGroupUnboundedCommutatorLengthHolds

open MathlibExt.GroupTheory.SimpleGroupUnboundedCommutatorLengthKourovka14Problem13Wanted

-- The same simple group has an obstruction for every prescribed positive length.
example : ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧
    ∀ n : ℕ, ∃ z ∈ commutator G, ∀ l : List (G × G), l.length = n + 1 →
      (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod ≠ z := by
  obtain ⟨G, inst, hs, hu⟩ := simpleGroupUnboundedCommutatorLength_holds
  let groupG := inst
  refine ⟨G, inst, hs, fun n => ?_⟩
  obtain ⟨z, hz, h⟩ := hu (n + 1)
  exact ⟨z, hz, fun l hl he => h ⟨l, hl.le, he⟩⟩

end MathlibExtTest.GroupTheory.SimpleGroupUnboundedCommutatorLengthKourovka14Problem13SimpleGroupUnboundedCommutatorLengthHolds
