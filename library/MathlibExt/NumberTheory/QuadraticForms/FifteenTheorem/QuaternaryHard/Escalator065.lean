/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Basic

/-!
# The fifteen theorem: the hard quaternary escalator number 65

The escalator
`[[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 4, 0], [0, -1, 0, 4]]`
(determinant 24) contains `x² + 2 y² - 2 y z + 4 z²` orthogonally to a vector of norm `168`, with
index `7`. By `QuaternaryHard.reps_of_sevenCoset` it represents `n` as soon as
`x² + 2 y² + 2 y z + 4 z²` represents `7 (7 n - 24 s²)` for some `s`, and Kaplansky's theorem
`QuaternaryHard.reps_formF` supplies such an `s` for each residue of `n` modulo `12` (for
`n ≡ 7, 10` the sublattice `x² + 2 y² + 6 z²` represents `n` itself). The finitely many smaller
values are checked from a table.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard

/-- The vectors of the index-seven coset of escalator 65. -/
lemma escalator4_065_coset (X Y t s : ℤ) :
    7 * evalQ (ofList 4 escalator4_065) ![X, Y + 3 * t + 1 * s, -t, s] =
      7 * X ^ 2 + 14 * Y ^ 2 + 14 * Y * (1 * s + 7 * t) + 4 * (1 * s + 7 * t) ^ 2 +
        24 * s ^ 2 := by
  simp [evalQ, ofList, escalator4_065, Fin.sum_univ_four]
  ring

/-- The sublattice `x² + 2 y² + 6 z²` of escalator 65. -/
lemma escalator4_065_sub (a b c : ℤ) :
    evalQ (ofList 4 escalator4_065) ![a, b + c, c, c] = a ^ 2 + 2 * b ^ 2 + 6 * c ^ 2 := by
  simp [evalQ, ofList, escalator4_065, Fin.sum_univ_four]
  ring

/-- Representations of `1, …, 3` by escalator 65 -/
def table065 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [-1, -1, 0, 0]]

/-- Escalator 65 represents every positive integer. -/
theorem reps_escalator4_065 (T : TernaryFacts) (X : HardFacts) {n : ℕ} (hn : 0 < n) :
    Represents (ofList 4 escalator4_065) n := by
  by_cases hs : n ≤ table065.length
  · exact reps_of_table (by decide +kernel) hn hs
  have hs' : 4 ≤ n := by
    have : table065.length = 3 := by decide +kernel
    omega
  have hco := fun s => reps_of_sevenCoset (L := escalator4_065) (n := n) (s := s) 24 1 1
    escalator4_065_coset (by decide)
  have h12 : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 12
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · obtain ⟨a, b, c, h⟩ := reps_three_iff.mp (T.reps_126 n hn (not_inExc_of_mod (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)))
    refine ⟨![a, b + c, c, c], ?_⟩
    rw [escalator4_065_sub, ← h]
    simp [evalQ, ofList, Fin.sum_univ_three]
    ring
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · obtain ⟨a, b, c, h⟩ := reps_three_iff.mp (T.reps_126 n hn (not_inExc_of_mod (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)))
    refine ⟨![a, b + c, c, c], ?_⟩
    rw [escalator4_065_sub, ← h]
    simp [evalQ, ofList, Fin.sum_univ_three]
    ring
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))

end MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard
