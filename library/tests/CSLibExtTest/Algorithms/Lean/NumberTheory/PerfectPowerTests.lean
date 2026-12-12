/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.NumberTheory.PerfectPower
meta import CSLibExt.Algorithms.Lean.NumberTheory.PerfectPower

/-!
# Perfect-power detection tests

Run the detector and binary search directly, and check the theorem's public interface.
-/

namespace Cslib.Algorithms.Lean.PerfectPowerTests

open Cslib.Algorithms.Lean.PerfectPower

-- Empty exponent range, a composite non-power, the upper exponent endpoint, and base 3.
#guard (detect 2).ret == false && (detect 2).time == (0, 6)
#guard (detect 63).ret == false && (detect 63).time == (4, 330)
#guard (detect 64).ret == true && (detect 64).time == (1, 153)
#guard (detect 81).ret == true && (detect 81).time == (3, 361)
#guard Nat.log2 64 == 6 && 2 ^ (6 : ℕ) == (64 : ℕ)
example : Nat.nthRoot 6 64 ^ 6 = 64 := by decide
#guard (List.range' 2 (Nat.log2 63 - 1)).all (fun b => Nat.nthRoot b 63 ^ b != 63)

-- On 63 the cube root is strictly between the two adjacent cube bounds.
#guard (bisectRoot 63 3).ret == 3 && (bisectRoot 63 3).time == (6, 84)
example : 3 ^ (3 : ℕ) ≤ (63 : ℕ) ∧ 63 < 4 ^ (3 : ℕ) := by decide
#guard (bisectRoot 64 6).ret == 2 && (bisectRoot 64 6).time.1 == 7
#guard (bisectRoot 63 0).ret == 1 && (bisectRoot 63 0).time == (0, 1)

-- An unsaturated power would be much wider than twelve bits, but its capped
-- accumulator times the largest possible trial base still fits in twelve bits.
example : min 64 (63 ^ (4 : ℕ)) * 63 < (2 ^ (12 : ℕ) : ℕ) := by decide

example : (detect 81).ret = true :=
  ((perfectPower_detection (n := 81) (by decide)).2.2.1).2 ⟨4, by decide⟩

end Cslib.Algorithms.Lean.PerfectPowerTests
