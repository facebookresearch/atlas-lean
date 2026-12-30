/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.SmallAudit

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

namespace Small

example : orderOf (2 : ZMod 73) = 9 :=
  (entry (q := (73, 9)) (by decide)).2.symm

example : 3 ∈ excluded := by
  classical
  rw [excluded, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by decide, fun h => (by decide : ¬(3 % 8 = 1 ∨ 3 % 8 = 7)) h.residue⟩

example : table.length = 50 := by decide

end Small

end MathlibExt.NumberTheory.EvenPseudoprimeSum
