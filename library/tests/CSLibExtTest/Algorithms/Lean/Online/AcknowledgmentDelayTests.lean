/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.AcknowledgmentDelay
import Mathlib.Tactic.NormNum

/-!
# Tests for acknowledging packets online

* One packet at time $0$: the rule pays $2$, acknowledging at time $0$ pays $1$.
* Packets at times $0$, $1/2$ and $3$, against the schedule that acknowledges once at time $3$:
  the rule costs at most twice that schedule.

Every hypothesis of the statements is proved.
-/

open Cslib.Algorithms.Lean.Online.AcknowledgmentDelay

namespace CSLibExtTest.Algorithms.Lean.Online.AcknowledgmentDelay

-- One packet.
example : cost (ruleAcks [0]).toFinset [0] = 2 ∧ cost {0} [0] = 1 :=
  cost_ruleAcks_singleton 0

-- Three packets and one late acknowledgment.
example : cost (ruleAcks [0, 1 / 2, 3]).toFinset [0, 1 / 2, 3] ≤ 2 * cost {3} [0, 1 / 2, 3] :=
  cost_ruleAcks_le fun x hx => ⟨3, Finset.mem_singleton_self 3, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num⟩

end CSLibExtTest.Algorithms.Lean.Online.AcknowledgmentDelay
