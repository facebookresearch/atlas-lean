/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmoothPrimePairsEH

/-!
# Tests for the six-shift sieve
-/

open Finset MetaMathlibExt MetaMathlibExt.SmoothPrimePairsEH

-- At zero modulo 151, only the first shift hits.
example : hit univ 0 0 151 = 1 ∧ hit (univ.erase 0) (shift 0) 0 151 = 0 := by
  constructor
  · exact ite_eq_left ⟨0, mem_univ _, Nat.ModEq.refl _⟩
  · exact ite_eq_right (by decide)

-- A shared prime has five, not six, labels and a single discount.
example : shared 7 7 = 5 * ((1 - (6 : ℝ) / 7) ^ 2 / 7) := by
  have hp : Nat.Prime 7 := by decide
  simp [shared, hp.primeFactors]

-- A repeated prime across coordinates must be discarded.
example : discount (7 * 7) = 0 := by
  exact ite_eq_right (fun h => Nat.squarefree_iff_prime_squarefree.mp h 7 (by decide) dvd_rfl)

-- The target uses only dyadic Elliott–Halberstam and has no consecutiveness requirement.
example : WantedExt.NumberTheory.Polymath8b.ElliottHalberstam →
    {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.2 < pq.1 ∧
      pq.1 - pq.2 ∈ Nat.smoothNumbers 6}.Infinite :=
  infinite_prime_pairs_smooth_5_gap_of_elliottHalberstam
