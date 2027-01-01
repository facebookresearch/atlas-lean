/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Networking.PacketCollisionWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Collision window for unit-length packets: tests

* Packets that start together, or half a unit apart in either order, collide.
* Packets that start exactly one unit apart, in either order, do not: the window is open at both
  ends, as each packet leaves the channel when its unit of time ends.
-/

namespace CSLibExtTest.Algorithms.Networking.PacketCollisionWindow

open Cslib.Algorithms.Networking

-- Two packets that start together collide.
example (t : ℝ) : (Set.Ico t (t + 1) ∩ Set.Ico t (t + 1)).Nonempty :=
  (unitPackets_collide_iff t t).2 ⟨by linarith, by linarith⟩

-- A packet that starts half a unit after, or before, another collides with it.
example : (Set.Ico (3 : ℝ) (3 + 1) ∩ Set.Ico (7 / 2) (7 / 2 + 1)).Nonempty :=
  (unitPackets_collide_iff 3 (7 / 2)).2 (by norm_num)

example : (Set.Ico (3 : ℝ) (3 + 1) ∩ Set.Ico (5 / 2) (5 / 2 + 1)).Nonempty :=
  (unitPackets_collide_iff 3 (5 / 2)).2 (by norm_num)

-- A packet that starts exactly one unit after, or before, another does not.
example (t : ℝ) : ¬ (Set.Ico t (t + 1) ∩ Set.Ico (t + 1) (t + 1 + 1)).Nonempty := fun h =>
  lt_irrefl _ ((unitPackets_collide_iff t (t + 1)).1 h).2

example (t : ℝ) : ¬ (Set.Ico t (t + 1) ∩ Set.Ico (t - 1) (t - 1 + 1)).Nonempty := fun h =>
  lt_irrefl _ ((unitPackets_collide_iff t (t - 1)).1 h).1

end CSLibExtTest.Algorithms.Networking.PacketCollisionWindow
