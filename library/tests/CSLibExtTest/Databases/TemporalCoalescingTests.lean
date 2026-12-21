/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TemporalCoalescing

namespace Cslib.Databases.TemporalCoalescingTests

open TemporalCoalescing

private def first : Row Bool := (false, ⟨(4, 5), by decide⟩)
private def touching : Row Bool := (false, ⟨(5, 7), by decide⟩)
private def separated : Row Bool := (false, ⟨(6, 7), by decide⟩)

-- The same payload is allowed across a positive gap, but not across adjacent periods.
example : Coalesced ({first, separated} : Finset (Row Bool)) ∧
    ¬ Coalesced ({first, touching} : Finset (Row Bool)) := by
  unfold Coalesced
  decide

-- Removing the second payload component makes two adjacent intervals value-equivalent.
example :
    let r : Finset (Row (Bool × Bool)) := {((false, false), first.2), ((false, true), touching.2)}
    Coalesced r ∧ ¬ Coalesced (project Prod.fst r) := by
  unfold Coalesced project
  decide

end Cslib.Databases.TemporalCoalescingTests
