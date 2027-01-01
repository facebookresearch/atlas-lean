/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.WaterJugs

/-!
# Tests for the two-jug puzzle

The examples check that with jugs of $3$ and $5$ litres the amount $4$ can be measured and the
amount $7$ cannot, that with jugs of $4$ and $6$ litres the amount $3$ cannot be measured and no
reachable state has $1$ litre in the first jug, and that with jugs of $3$ and $5$ litres some plan
of $6$ moves puts $4$ litres in a jug. The capacities are proved positive where the criterion is
used. In the example with no reachable state, the state is assumed reachable and refuted.
-/

namespace Cslib.Planning.WaterJugs

/-- With jugs of $3$ and $5$ litres, the amount $4$ can be measured. -/
example : ∃ s, (jugs 3 5).CanReach (0, 0) s ∧ (s.1 = 4 ∨ s.2 = 4) :=
  (measurable_iff (by decide) (by decide) 4).2 ⟨by decide, by decide⟩

/-- With jugs of $3$ and $5$ litres, the amount $7$ cannot be measured, though $\gcd(3, 5) = 1$
divides it. -/
example : ¬ ∃ s, (jugs 3 5).CanReach (0, 0) s ∧ (s.1 = 7 ∨ s.2 = 7) := by
  rw [measurable_iff (by decide) (by decide)]
  decide

/-- With jugs of $4$ and $6$ litres, the amount $3$ cannot be measured. -/
example : ¬ ∃ s, (jugs 4 6).CanReach (0, 0) s ∧ (s.1 = 3 ∨ s.2 = 3) := by
  rw [measurable_iff (by decide) (by decide)]
  decide

/-- With jugs of $4$ and $6$ litres, no reachable state has $1$ litre in the first jug. -/
example (y : ℕ) : ¬ (jugs 4 6).CanReach (0, 0) (1, y) := by
  intro h
  exact absurd (reachable_facts h).2.2.1 (by decide)

/-- With jugs of $3$ and $5$ litres, some plan of $6$ moves puts $4$ litres in a jug. -/
example : ∃ (μs : List Move) (s : ℕ × ℕ), μs.length = 6 ∧ (jugs 3 5).MTr (0, 0) μs s ∧
    (s.1 = 4 ∨ s.2 = 4) :=
  least_moves_three_five.1

end Cslib.Planning.WaterJugs
