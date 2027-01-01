/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Basic

/-!
# The fifteen theorem: the hard quaternary escalator number 66

The escalator
`[[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 4, -1], [0, 0, -1, 6]]`
(determinant 40) contains `x² + 2 y² - 2 y z + 4 z²` orthogonally to a vector of norm `280`, with
index `7`. By `QuaternaryHard.reps_of_sevenCoset` it represents `n` as soon as
`x² + 2 y² + 2 y z + 4 z²` represents `7 (7 n - 40 s²)` for some `s`, and Kaplansky's theorem
`QuaternaryHard.reps_formF` supplies such an `s` for each residue of `n` modulo `12`. The finitely
many smaller values are checked from a table.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard

/-- The vectors of the index-seven coset of escalator 66. -/
lemma escalator4_066_coset (X Y t s : ℤ) :
    7 * evalQ (ofList 4 escalator4_066) ![X, Y + 3 * t + 1 * s, -t, s] =
      7 * X ^ 2 + 14 * Y ^ 2 + 14 * Y * (2 * s + 7 * t) + 4 * (2 * s + 7 * t) ^ 2 +
        40 * s ^ 2 := by
  simp [evalQ, ofList, escalator4_066, Fin.sum_univ_four]
  ring

/-- Representations of `1, …, 51` by escalator 66, part 0. -/
def table066_0 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [-1, -1, 0, 0], [0, 0, -1, 0], [-1, 0, -1, 0], [0, 0, 0, -1],
    [-1, 0, 0, -1], [0, -1, 0, -1], [-1, -1, 0, -1], [-2, 0, 0, -1], [-3, -1, 0, 0], [0, 0, -1, 1],
    [-1, 0, -1, 1], [0, -2, 0, -1], [-1, -2, 0, -1], [0, -1, 1, -1], [-1, -1, 1, -1],
    [0, 0, -2, -1], [-1, 0, -2, -1], [-2, 0, -2, 0], [-1, -2, 1, 1], [0, -1, 2, 0], [-1, -1, 2, 0],
    [0, 0, 0, -2], [-1, 0, 0, -2], [0, -1, 0, -2], [-1, -1, 0, -2], [-2, 0, 0, -2], [-1, -1, 1, 2],
    [-2, -1, 0, -2], [-1, -1, -2, -2], [0, 0, -1, 2], [-1, 0, -1, 2], [0, -2, 2, 1],
    [-1, -2, 2, 1], [0, -1, 1, -2], [-1, -1, 1, -2], [0, -1, 2, 2], [-1, -1, 2, 2],
    [-2, -1, 1, -2]]

/-- Representations of `1, …, 51` by escalator 66, part 1. -/
def table066_1 : List (List ℤ) :=
  [[-3, 0, -1, 2], [0, -2, 2, -1], [-1, -2, 2, -1], [0, -2, 1, -2], [-1, -2, 1, -2],
    [0, -1, -2, 2], [-1, -1, -2, 2], [0, 0, -2, 2], [-1, 0, -2, 2], [-2, -1, -2, 2],
    [-3, -3, 0, -2]]

/-- Representations of `1, …, 51` by escalator 66. -/
def table066 : List (List ℤ) :=
  table066_0 ++ table066_1

/-- Escalator 66 represents every positive integer. -/
theorem reps_escalator4_066 (X : HardFacts) {n : ℕ} (hn : 0 < n) :
    Represents (ofList 4 escalator4_066) n := by
  by_cases hs : n ≤ table066.length
  · exact reps_of_table (by decide +kernel) hn hs
  have hs' : 52 ≤ n := by
    have : table066.length = 51 := by decide +kernel
    omega
  have hco := fun s => reps_of_sevenCoset (L := escalator4_066) (n := n) (s := s) 40 2 1
    escalator4_066_coset (by decide)
  have h12 : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 12
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 3 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 3 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))

end MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard
