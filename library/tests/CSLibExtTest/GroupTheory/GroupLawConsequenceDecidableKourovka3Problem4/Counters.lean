/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Counters

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.Machine

example (i : ℕ) : regs (p i * 1) i = 1 := by
  rw [inc i one_ne_zero, Function.update_self]
  simp [regs]

example (n : ℕ) : done [] 0 (p 0 ^ n) := ⟨0, le_rfl⟩

example (P : List Cslib.Decidability.CounterInstr) (e : Rule) (he : e ∈ rules P) :
    nonhalting P e.q e.r = nonhalting P e.q' e.r := by
  simpa using transition he 0

example (P : List Cslib.Decidability.CounterInstr) (q : ℕ) :
    nonhalting P q (-1) = 0 := by
  by_contra h
  exact absurd (supported P q _ h) (by decide)

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.Machine
