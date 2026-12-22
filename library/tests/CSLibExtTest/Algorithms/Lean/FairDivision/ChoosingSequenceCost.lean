/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.FairDivision.ChoosingSequenceCost
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the cost of the choosing sequence

Two agents value three goods at `1, 5, 3` and `4, 2, 6`, and the allocation `A'` of the ordered
instance gives its goods `0` and `2` to agent `0` and the good `1` to agent `1`. The choosing
sequence returns the choosing-sequence allocation of `A'` with `3 · 2 / 2 = 3` comparisons: two in
the first round and one in the second.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.FairDivision.ChoosingSequenceCostTests

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- The values. -/
noncomputable def v : Fin 2 → Fin 3 → ℝ := ![![1, 5, 3], ![4, 2, 6]]

/-- The allocation of the ordered instance. -/
def A' : Fin (Fintype.card (Fin 3)) → Fin 2 := ![0, 1, 0]

example : (choosingSequence v A').ret = choosingAllocation v A' :=
  (choosingSequence_ret_time v A').1

example : (choosingSequence v A').time = 3 := by
  rw [(choosingSequence_ret_time v A').2, Fintype.card_fin]

end Cslib.Algorithms.Lean.FairDivision.ChoosingSequenceCostTests
