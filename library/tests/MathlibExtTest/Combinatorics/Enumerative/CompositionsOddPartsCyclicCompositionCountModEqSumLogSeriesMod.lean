/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCyclicCompositionCountModEqSumLogSeriesMod

/-!
# Tests for the cyclic composition formula

Evaluates the divisor sum of Bowman's formula through small counts of cyclic compositions: all
parts with an odd or an even number of parts, odd parts with a nonzero residue modulo three, and the empty case `n = 0`.

Source: Joshua P. Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6, Theorem 3.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.CompositionsOddPartsCyclicCompositionCountModEqSumLogSeriesMod

open MetaMathlibExt

-- The cyclic compositions of `4` are `4`, `3+1`, `2+2`, `2+1+1` and `1+1+1+1`.
private theorem counts_four :
    cyclicCompositionCountMod (setMultiplicity Set.univ) 2 1 4 = 2 ∧
      cyclicCompositionCountMod (setMultiplicity Set.univ) 2 0 4 = 3 := by
  decide

-- The cyclic odd-part compositions of `6` with a number of parts congruent to `2` modulo `3`
-- are `5+1` and `3+3` (five odd parts cannot sum to `6`).
private theorem count_odd_three_two_six :
    cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 3 2 6 = 2 := by
  decide

example : (∑ k ∈ (4 : ℕ).divisors, ∑ s ∈ (Finset.range 2).filter (fun s => k * s % 2 = 1),
    ((Nat.totient k : ℚ) / k) * PowerSeries.coeff (4 / k)
      ((logSeriesMod 2 s).subst (partSeries (setMultiplicity Set.univ)))) = 2 := by
  have h := cyclicCompositionCountMod_eq_sum_logSeriesMod Set.univ (m := 2) (q := 1)
    (by decide) 4
  rw [counts_four.1] at h
  exact_mod_cast h.symm

example : (∑ k ∈ (4 : ℕ).divisors, ∑ s ∈ (Finset.range 2).filter (fun s => k * s % 2 = 0),
    ((Nat.totient k : ℚ) / k) * PowerSeries.coeff (4 / k)
      ((logSeriesMod 2 s).subst (partSeries (setMultiplicity Set.univ)))) = 3 := by
  have h := cyclicCompositionCountMod_eq_sum_logSeriesMod Set.univ (m := 2) (q := 0)
    (by decide) 4
  rw [counts_four.2] at h
  exact_mod_cast h.symm

example : (∑ k ∈ (6 : ℕ).divisors, ∑ s ∈ (Finset.range 3).filter (fun s => k * s % 3 = 2),
    ((Nat.totient k : ℚ) / k) * PowerSeries.coeff (6 / k)
      ((logSeriesMod 3 s).subst (partSeries (setMultiplicity {a | Odd a})))) = 2 := by
  have h := cyclicCompositionCountMod_eq_sum_logSeriesMod {a | Odd a} (m := 3) (q := 2)
    (by decide) 6
  rw [count_odd_three_two_six] at h
  exact_mod_cast h.symm

-- Both sides vanish at `n = 0`: there is no nonempty composition of `0`.
example : (cyclicCompositionCountMod (setMultiplicity Set.univ) 2 1 0 : ℚ) = 0 := by
  rw [cyclicCompositionCountMod_eq_sum_logSeriesMod Set.univ (by decide) 0]
  simp

end MathlibExtTest.Combinatorics.Enumerative.CompositionsOddPartsCyclicCompositionCountModEqSumLogSeriesMod
