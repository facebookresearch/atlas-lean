/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.Saliquant
import Mathlib.Tactic

open MathlibExt.GameTheory.Saliquant MetaMathlibExt.SpragueGrundy

namespace MathlibExtTest.GameTheory.Saliquant

-- No moves at zero, one or two. At 94 the removal 47 is prohibited, but 49 is legal.
example : moves 0 = ∅ ∧ moves 1 = ∅ ∧ moves 2 = ∅ ∧ 47 ∉ moves 94 ∧ 45 ∈ moves 94 := by
  decide

-- On odd heaps a move to any smaller odd heap in particular realizes its exact nimber.
example : 73 ∈ moves 111 ∧ nimber 73 = 36 ∧ nimber 111 = 55 :=
  ⟨by decide, nimber_odd 36, nimber_odd 55⟩

private theorem value94 : nimber 94 = 23 := nimber_twice_prime (p := 47) (by decide) (by decide)

-- The result is heap equivalence, not just the fact that 94 is winning.
example : Equiv (game 94) (nimHeap 23) := by
  rw [← value94]
  exact (sprague_grundy (game 94)).choose_spec

-- The missing value really is absent, and the last smaller one is reached at heap 45.
example : (∀ m ∈ moves 94, nimber m ≠ 23) ∧ (45 ∈ moves 94 ∧ nimber 45 = 22) := by
  exact ⟨value94 ▸ (nimber_mex 94).1, by decide, nimber_odd 22⟩

-- For odd part 1 the divisor is forced. This also witnesses why odd primality alone
-- does not suffice: from twice the prime 31 one can reach heap 32 of nimber 15.
private theorem value32 : nimber 32 = 15 := by
  obtain ⟨d, _, hd, _, he⟩ := even_odd_part 0 4
  have h1 : d = 1 := Nat.dvd_one.mp hd
  change 2 * nimber 32 + d + 1 = 32 at he
  omega

example : 32 ∈ moves 62 ∧ nimber 62 ≠ 15 := by
  have hm : 32 ∈ moves 62 := by decide
  exact ⟨hm, value32 ▸ ((nimber_mex 62).1 _ hm).symm⟩

-- The upper bound is strict even on an input attaining the prime formula.
example : 2 * nimber 118 < 118 ∧ nimber 118 = 29 :=
  ⟨twice_nimber_lt (by decide), nimber_twice_prime (p := 59) (by decide) (by decide)⟩

#print axioms MathlibExt.GameTheory.Saliquant.nimber_twice_prime
#print axioms MathlibExt.GameTheory.Saliquant.even_odd_part

end MathlibExtTest.GameTheory.Saliquant
