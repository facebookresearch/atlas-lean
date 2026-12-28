/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.Queue.Peek
public meta import CSLibExt.Algorithms.Lean.DataStructures.Queue.Peek

/-! # Queue peek tests -/

public section

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.privateModule false

namespace Cslib.Algorithms.Lean.Queue.PeekTests

private def queued : Std.Queue Nat :=
  (Std.Queue.empty.enqueue 1).enqueue 2 |>.enqueue 3

#guard contents queued == [1, 2, 3]
#guard peek? queued == some 1
#guard peek? (Std.Queue.empty : Std.Queue Nat) == none
#guard (normalize queued).dList == [1, 2, 3]
#guard (normalize queued).eList == []
#guard Amortized.normalizeCost queued == 3
#guard Amortized.dequeueCost (normalize queued) == 1

example (q : Std.Queue Nat) : contents (normalize q) = contents q :=
  contents_normalize q

example (q : Std.Queue Nat) :
    Amortized.normalizeCost q + Amortized.potential (normalize q) =
      Amortized.potential q :=
  Amortized.normalizeCost_add_potential q

end Cslib.Algorithms.Lean.Queue.PeekTests
