/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Games.ParityHistory

/-!
# Tests for history-dependent strategies in parity games
-/

namespace Cslib.Games.ParityGame.ParityHistoryTests

-- Ignoring the past recovers the positional winning predicate.
example {V : Type*} {G : ParityGame V} {p : Player} (σ : G.PositionalStrategy p) (v : V) :
    WinsFromWithHistory (fun _ => σ) (G.WonBy p) v ↔ WinsFrom σ v := Iff.rfl

private def arena : ParityGame Bool where
  owner _ := .even
  Move _ _ := True
  priority b := b.toNat
  serial _ := ⟨false, trivial⟩

private def remember : List Bool → arena.PositionalStrategy .even := fun past =>
  ⟨fun _ => past.headD false, fun _ _ => trivial⟩

-- On the prefix true, false, true, the first choice uses the default, the second the start.
#guard (remember []).next true == false
#guard (remember [true]).next false == true
#guard (remember [true, false]).next true == true

end Cslib.Games.ParityGame.ParityHistoryTests
