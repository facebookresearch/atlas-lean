/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Basic

/-!
# The fifteen theorem: the hard quaternary escalator number 71

The escalator
`[[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 4, -1], [0, -1, -1, 7]]`
(determinant 41) contains `x² + 2 y² - 2 y z + 4 z²` orthogonally to a vector of norm `287`, with
index `7`. By `QuaternaryHard.reps_of_sevenCoset` it represents `n` as soon as
`x² + 2 y² + 2 y z + 4 z²` represents `7 (7 n - 41 s²)` for some `s`, and Kaplansky's theorem
`QuaternaryHard.reps_formF` supplies such an `s` for each residue of `n` modulo `12`. The finitely
many smaller values are checked from a table.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard

/-- The vectors of the index-seven coset of escalator 71. -/
lemma escalator4_071_coset (X Y t s : ℤ) :
    7 * evalQ (ofList 4 escalator4_071) ![X, Y + 3 * t + 2 * s, -t, s] =
      7 * X ^ 2 + 14 * Y ^ 2 + 14 * Y * (3 * s + 7 * t) + 4 * (3 * s + 7 * t) ^ 2 +
        41 * s ^ 2 := by
  simp [evalQ, ofList, escalator4_071, Fin.sum_univ_four]
  ring

/-- Representations of `1, …, 52` by escalator 71, part 0. -/
def table071_0 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [-1, -1, 0, 0], [0, 0, -1, 0], [-1, 0, -1, 0], [-2, -1, 0, 0],
    [0, 0, 0, -1], [-1, 0, 0, -1], [0, 0, -1, -1], [-1, 0, -1, -1], [0, -1, 0, 1], [-1, -1, 0, 1],
    [0, 0, -1, 1], [-1, 0, -1, 1], [0, -1, -1, 1], [-1, -1, -1, 1], [-1, 0, -2, 0],
    [-2, -1, -2, 0], [0, -2, 0, 1], [-2, 0, -2, 0], [0, -2, -1, 1], [0, -1, 2, 0], [-1, -1, 2, 0],
    [0, -1, -1, -2], [0, -2, 1, 1], [0, -1, 0, -2], [0, 0, -2, 1], [0, 0, 0, -2], [-1, 0, 0, -2],
    [-2, -1, 0, -2], [0, -1, 2, -1], [-2, 0, 0, -2], [-1, -2, 2, 0], [0, -1, 0, 2], [-1, -1, 0, 2],
    [0, 0, -1, 2], [-1, 0, -1, 2], [-2, -1, 0, 2], [0, -2, 2, -1], [0, -1, -1, 2]]

/-- Representations of `1, …, 52` by escalator 71, part 1. -/
def table071_1 : List (List ℤ) :=
  [[-1, -1, -1, 2], [-4, -1, 0, -2], [-2, -2, 2, -1], [0, -2, 0, 2], [-1, -2, 0, 2], [0, -1, 2, 2],
    [-1, -1, 2, 2], [0, -2, -1, 2], [-1, -2, -1, 2], [-2, -1, 2, 2], [0, -3, 2, -1], [0, 0, -2, 2]]

/-- Representations of `1, …, 52` by escalator 71. -/
def table071 : List (List ℤ) :=
  table071_0 ++ table071_1

/-- Escalator 71 represents every positive integer. -/
theorem reps_escalator4_071 (X : HardFacts) {n : ℕ} (hn : 0 < n) :
    Represents (ofList 4 escalator4_071) n := by
  by_cases hs : n ≤ table071.length
  · exact reps_of_table (by decide +kernel) hn hs
  have hs' : 53 ≤ n := by
    have : table071.length = 52 := by decide +kernel
    omega
  have hco := fun s => reps_of_sevenCoset (L := escalator4_071) (n := n) (s := s) 41 3 2
    escalator4_071_coset (by decide)
  have h12 : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 12
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 3 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 2 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))

end MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard
