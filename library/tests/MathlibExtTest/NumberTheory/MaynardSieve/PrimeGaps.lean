/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaynardSieve.PrimeGaps

/-!
# Tests for Maynard's bound on prime gaps under Elliott–Halberstam
-/

namespace MathlibExtTest.NumberTheory.MaynardSieve.PrimeGaps

open Filter MathlibExt.NumberTheory MathlibExt.NumberTheory.GPYMaynard
open MathlibExt.NumberTheory.MaynardSieve WantedExt.NumberTheory.Polymath8b
open WantedExt.NumberTheory.PrimeGapBounds

example : ElliottHalberstam → primeGapLiminf ≤ 12 := maynardElliottHalberstamUpperBound

/-- Under the Elliott–Halberstam conjecture, infinitely many prime gaps are at most `12`. -/
example (hEH : ElliottHalberstam) : {n : ℕ | primeGap n ≤ 12}.Infinite :=
  (primeGapLiminf_le_iff_infinite 12).mp (maynardElliottHalberstamUpperBound hEH)

/-- Under the Elliott–Halberstam conjecture, infinitely many `n` have two different `a < b` in
`{0, 2, 6, 8, 12}` with `n + a` and `n + b` prime. -/
example (hEH : ElliottHalberstam) :
    {n : ℕ | ∃ a ∈ ({0, 2, 6, 8, 12} : Finset ℕ), ∃ b ∈ ({0, 2, 6, 8, 12} : Finset ℕ),
      a ≠ b ∧ (n + a).Prime ∧ (n + b).Prime}.Infinite := by
  refine (infinite_one_lt_primeShiftCount_of_elliottHalberstam hEH).mono fun n hn => ?_
  have hn' : 1 < primeShiftCount {0, 2, 6, 8, 12} n := by exact_mod_cast hn
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hn'
  rw [Finset.mem_filter] at ha hb
  exact ⟨a, ha.1, b, hb.1, hab, ha.2, hb.2⟩

end MathlibExtTest.NumberTheory.MaynardSieve.PrimeGaps
