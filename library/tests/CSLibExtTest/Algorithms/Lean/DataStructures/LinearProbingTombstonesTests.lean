/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.LinearProbingTombstones
public meta import CSLibExt.Algorithms.Lean.DataStructures.LinearProbingTombstones

/-! # Tests for linear probing with tombstones and periodic rebuilding -/

namespace Cslib.Algorithms.Lean.LinearProbingTombstonesTests

open LinearProbingTombstones

private def step := (linear_probing_with_tombstones (K := Nat) 4 (by decide)
  (fun _ => 3) 2 (by decide)).val.step

private def before : State Nat 4 := ⟨#v[.key 8, .tombstone, .free, .tombstone], 1⟩

-- The second successful insertion triggers a rebuild with collisions across the end of the table.
#guard (step before (.insert 4)).map (fun s => (s.table.toList, s.insertions)) =
  some ([.key 4, .free, .free, .key 8], 0)

#guard (step before (.insert 8)).isNone

end Cslib.Algorithms.Lean.LinearProbingTombstonesTests
