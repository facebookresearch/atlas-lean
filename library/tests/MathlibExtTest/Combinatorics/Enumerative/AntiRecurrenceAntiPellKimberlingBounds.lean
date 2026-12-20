/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AntiRecurrenceAntiPellKimberlingBounds

/-!
# Kimberling's bounds for the anti-Pell numbers: tests

These examples exercise the anti-Pell bound and both complement bounds at positive indices.

Source: Robbert Fokkink and Gandhar Joshi, *Anti-Recurrence Sequences*, INTEGERS 26 (2026),
Article A24, Theorem 1 (`integers-2026-A24-thm-1`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AntiRecurrenceAntiPellKimberlingBounds

open MetaMathlibExt

example : 46 ≤ (antiRecurrence [1, 2] 7 : ℤ) ∧
    (antiRecurrence [1, 2] 7 : ℤ) ≤ 48 := by
  have h := (antiPell_kimberling_bounds (n := 7) (by decide)).1
  omega

example : antiRecurrenceComplement [1, 2] 9 = 10 := by
  have h := (antiPell_kimberling_bounds (n := 5) (by decide)).2.1
  change 0 ≤ 3 * (antiRecurrenceComplement [1, 2] 9 : ℤ) - 35 + 6 ∧
    3 * (antiRecurrenceComplement [1, 2] 9 : ℤ) - 35 + 6 ≤ 3 at h
  omega

example : antiRecurrenceComplement [1, 2] 12 = 14 := by
  have h := (antiPell_kimberling_bounds (n := 6) (by decide)).2.2
  change 0 ≤ 3 * (antiRecurrenceComplement [1, 2] 12 : ℤ) - 42 + 2 ∧
    3 * (antiRecurrenceComplement [1, 2] 12 : ℤ) - 42 + 2 ≤ 3 at h
  omega

end MathlibExtTest.Combinatorics.Enumerative.AntiRecurrenceAntiPellKimberlingBounds
