/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ThueMorseReducedComplexity

open MathlibExt.Combinatorics.ReducedComplexitiesWanted MetaMathlibExt

private theorem double_change (i : ℕ) :
    (if thueMorse (2 * i) = thueMorse (2 * i + 1) then (0 : ℕ) else 1) = 1 := by
  rw [thueMorse_double, thueMorse_double_add_one]
  cases thueMorse i <;> decide

-- The first two length-two factors have respectively one change and no changes.
-- The length-three factors at positions 0 and 2 have respectively one and two changes.
example :
    let c (i : ℕ) : ℕ := if thueMorse i = thueMorse (i + 1) then 0 else 1
    c 0 = 1 ∧ c 1 = 0 ∧ c 0 + c 1 = 1 ∧ c 2 + c 3 = 2 := by
  let c (i : ℕ) : ℕ := if thueMorse i = thueMorse (i + 1) then 0 else 1
  change c 0 = 1 ∧ c 1 = 0 ∧ c 0 + c 1 = 1 ∧ c 2 + c 3 = 2
  have sameAtOne : thueMorse 1 = thueMorse 2 := by
    rw [show 2 = 2 * 1 by decide, thueMorse_double]
  have diffAtThree : thueMorse 3 ≠ thueMorse 4 := by
    rw [show 3 = 2 * 1 + 1 by decide, show 4 = 2 * 2 by decide,
      thueMorse_double_add_one, thueMorse_double, ← sameAtOne]
    cases thueMorse 1 <;> decide
  have h₀ : c 0 = 1 := double_change 0
  have h₁ : c 1 = 0 := by simp [c, sameAtOne]
  have h₂ : c 2 = 1 := double_change 1
  have h₃ : c 3 = 1 := by simp [c, diffAtThree]
  simp [h₀, h₁, h₂, h₃]

-- The previously proved even-length and extrema recurrences determine both short counts
-- without using the odd-length reduced-complexity recurrence.
example : rhoRed thueMorse 1 = 2 ∧ rhoRed thueMorse 2 = 4 ∧ rhoRed thueMorse 3 = 4 := by
  obtain ⟨h₄min, h₄max, _, h₆max⟩ := minAlt_maxAlt_four_mul 1 (by decide)
  obtain ⟨h₄min', h₄max', _, _⟩ := minAlt_maxAlt_two_mul 2 (by decide)
  obtain ⟨_, h₆max', _, _⟩ := minAlt_maxAlt_two_mul 3 (by decide)
  have even : rhoRed thueMorse 2 = rhoRed thueMorse 1 + 2 := (rhoRed_thueMorse_even 0).2
  have h₂ := rhoRed_thueMorse_eq_maxAlt_sub_minAlt 1
  have h₃ := rhoRed_thueMorse_eq_maxAlt_sub_minAlt 2
  simp only [Nat.reduceMul, Nat.reduceAdd] at h₄min h₄max h₆max h₄min' h₄max' h₆max' h₂ h₃
  have hsum : minAlt 2 + maxAlt 2 = 1 := by omega
  -- Reversed endpoints would give a zero count, contrary to the even-length recurrence.
  have hlo : minAlt 2 = 0 := by omega
  have hhi : maxAlt 2 = 1 := by omega
  have hlo' : minAlt 3 = 1 := by omega
  have hhi' : maxAlt 3 = 2 := by omega
  omega

example : rhoRed thueMorse 3 = rhoRed thueMorse 2 :=
  rhoRed_thueMorse_odd 3 ⟨1, by decide⟩
