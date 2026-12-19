/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.RoundRobinCoordinator

/-!
# Tests for round-robin coordinators

Concrete schedules checked against the definition, then fed to the theorem.

* Three processes `0`, `1`, `2`: the coordinators of rounds `3` to `7` are `0`, `1`, `2`, `0`, `1`.
* Four processes: every process coordinates some round of the window `10`, ..., `13`, and with at
  most two faulty processes the window `5`, `6`, `7` has a correct coordinator.
* The window length `t + 1` cannot drop to `t`: with three processes and the two faulty
  processes `0` and `1`, both coordinators of rounds `3` and `4` are faulty.
-/

@[expose] public section

namespace Cslib.Distributed.RoundRobin.Tests

/-! ### Three processes -/

-- The coordinators of rounds `3` to `7` cycle through the list.
example : [0, 1, 2][3 % 3] = 0 ∧ [0, 1, 2][4 % 3] = 1 ∧ [0, 1, 2][5 % 3] = 2 ∧
    [0, 1, 2][6 % 3] = 0 ∧ [0, 1, 2][7 % 3] = 1 := by
  decide

-- With the faulty processes `0` and `1`, the two rounds `3` and `4` both have faulty
-- coordinators, so a window of `t = 2` rounds can miss every correct coordinator.
example : [0, 1, 2][3 % 3] ∈ ({0, 1} : Finset ℕ) ∧ [0, 1, 2][4 % 3] ∈ ({0, 1} : Finset ℕ) := by
  decide

/-! ### Four processes -/

-- Every process coordinates some round of the window `10`, `11`, `12`, `13`.
example (p : ℕ) (hp : p ∈ [0, 1, 2, 3]) :
    ∃ r, 10 ≤ r ∧ r < 10 + 4 ∧ [0, 1, 2, 3][r % 4]'(Nat.mod_lt r (by decide)) = p :=
  (coordinators_reach_every_process_and_avoid_faulty [0, 1, 2, 3] (by decide) (by decide)).1
    p hp 10

-- With the faulty processes `1` and `2` (so `t = 2`), the window `5`, `6`, `7` has a round
-- whose coordinator is correct.
example : ∃ r, 5 ≤ r ∧ r < 5 + (2 + 1) ∧
    [0, 1, 2, 3][r % 4]'(Nat.mod_lt r (by decide)) ∉ ({1, 2} : Finset ℕ) :=
  (coordinators_reach_every_process_and_avoid_faulty [0, 1, 2, 3] (by decide) (by decide)).2
    2 {1, 2} (by decide) (by decide) 5

end Cslib.Distributed.RoundRobin.Tests
