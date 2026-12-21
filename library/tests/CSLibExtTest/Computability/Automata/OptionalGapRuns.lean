/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.OptionalGapRuns

/-! # Overlapping matches with the same sequence of consumed edge labels -/

namespace CSLibExtTest.OptionalGapRuns

open OptionalGap

-- 10101 contains two overlapping long patterns. Their complete paths are different although
-- both consume all five bits without any epsilon transition, so the label sequences coincide.
example : let ps := acceptingRuns [true,false,true,false,true]
    ps.card = 2 ∧ (ps.image fun p => p.map Prod.fst).card = 1 := by decide

-- Two short patterns, one at each adjacent pair. Both accepting runs have one silent edge.
example : let ps := acceptingRuns [true,true,true]
    ps.card = 2 ∧ ∀ p ∈ ps, p.length = 4 := by decide

-- Two intervening zeros are not optional: neither that word nor the empty word is accepted.
example : [true,false,false,true] ∉ machine.accepts ∧ [] ∉ machine.accepts := by
  simp only [accepts_iff_infix]
  decide

end CSLibExtTest.OptionalGapRuns
