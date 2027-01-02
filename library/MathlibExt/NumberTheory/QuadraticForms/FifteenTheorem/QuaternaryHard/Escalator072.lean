/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The fifteen theorem: the hard quaternary escalator number 72

The escalator
`[[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 4, 0], [0, -1, 0, 7]]`
(determinant 45) contains `x² + 2 y² - 2 y z + 4 z²` orthogonally to a vector of norm `315`, with
index `7`. By `QuaternaryHard.reps_of_sevenCoset` it represents `n` as soon as
`x² + 2 y² + 2 y z + 4 z²` represents `7 (7 n - 45 s²)` for some `s`, and Kaplansky's theorem
`QuaternaryHard.reps_formF` supplies such an `s` for each residue of `n` modulo `12` (for `n ≡ 10`
the sublattice `2 (x² + 2 y² - 2 y z + 5 z²) ⊥ ⟨90⟩` takes over). The finitely many smaller values
are checked from a table.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard

/-- The vectors of the index-seven coset of escalator 72. -/
lemma escalator4_072_coset (X Y t s : ℤ) :
    7 * evalQ (ofList 4 escalator4_072) ![X, Y + 3 * t + 1 * s, -t, s] =
      7 * X ^ 2 + 14 * Y ^ 2 + 14 * Y * (1 * s + 7 * t) + 4 * (1 * s + 7 * t) ^ 2 +
        45 * s ^ 2 := by
  simp [evalQ, ofList, escalator4_072, Fin.sum_univ_four]
  ring

/-- The sublattice `2 (x² + 2 y² - 2 y z + 5 z²) ⊥ ⟨90⟩` of escalator 72, of index `12`. -/
lemma escalator4_072_sub (a b c t : ℤ) :
    evalQ (ofList 4 escalator4_072) ![-2 * b + c, -a - c + t, -c + 4 * t, -c - 2 * t] =
      2 * (a ^ 2 + 2 * b ^ 2 - 2 * b * c + 5 * c ^ 2) + 90 * t ^ 2 := by
  simp [evalQ, ofList, escalator4_072, Fin.sum_univ_four]
  ring

lemma evalQ_1_25 (a b c : ℤ) :
    evalQ (ofList 3 [[1, 0, 0], [0, 2, -1], [0, -1, 5]]) ![a, b, c] =
      a ^ 2 + 2 * b ^ 2 - 2 * b * c + 5 * c ^ 2 := by
  simp [evalQ, ofList, Fin.sum_univ_three]
  ring

/-- Representations of `1, …, 361` by escalator 72, part 0. -/
def table072_0 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [-1, -1, 0, 0], [0, 0, -1, 0], [-1, 0, -1, 0], [-2, -1, 0, 0],
    [0, 0, 0, -1], [-1, 0, 0, -1], [-1, -1, 1, 0], [-1, -1, -1, -1], [0, -1, 0, 1], [-1, -1, 0, 1],
    [0, -1, -1, 1], [-1, -1, -1, 1], [-2, -1, 0, 1], [0, 0, -2, 0], [0, -1, 1, 1], [-1, -1, 1, 1],
    [0, -2, 0, 1], [-2, 0, -2, 0], [-2, -1, 1, 1], [0, -1, 2, 0], [0, 0, -2, -1], [-1, 0, -2, -1],
    [-3, 0, -2, 0], [0, -1, 0, -2], [-1, -1, 0, -2], [0, 0, 0, -2], [-1, 0, 0, -2],
    [-2, -1, 0, -2], [0, -1, 2, 1], [0, 0, -1, -2], [-1, 0, -1, -2], [0, -1, 0, 2], [-1, -1, 0, 2],
    [0, -1, -1, 2], [-1, -1, -1, 2], [-2, -1, 0, 2], [-1, -1, -2, -2], [0, -1, 1, 2]]

/-- Representations of `1, …, 361` by escalator 72, part 1. -/
def table072_1 : List (List ℤ) :=
  [[-1, -1, 1, 2], [-2, -1, -2, -2], [0, -2, 2, 1], [0, -2, 0, 2], [-1, -2, 0, 2], [0, -1, -2, 2],
    [-1, -1, -2, 2], [-2, -2, 0, 2], [0, -1, 3, -1], [-2, -1, -2, 2], [-2, -3, 2, -1],
    [0, -2, 1, 2], [-1, -2, 1, 2], [0, -1, 2, 2], [-1, -1, 2, 2], [-2, -2, 1, 2], [-1, -2, 3, 0],
    [-2, -1, 2, 2], [0, -1, 0, -3], [-1, -1, 0, -3], [0, -1, -1, -3], [-1, -1, -1, -3],
    [0, 0, 0, -3], [-1, 0, 0, -3], [0, -1, 1, -3], [-1, -1, 1, -3], [0, 0, -1, -3], [0, -2, 2, 2],
    [-1, -2, 2, 2], [-3, -1, -1, -3], [0, -1, 0, 3], [-2, -2, 2, 2], [0, -1, -1, 3],
    [-1, -1, -1, 3], [-2, -1, 0, 3], [0, -1, 3, 2], [0, -1, 1, 3], [-1, -1, 1, 3], [0, 0, -2, -3],
    [-1, 0, -2, -3]]

/-- Representations of `1, …, 361` by escalator 72, part 2. -/
def table072_2 : List (List ℤ) :=
  [[-2, -1, 1, 3], [-3, -1, -1, 3], [0, -2, 0, 3], [-1, -2, 0, 3], [0, -3, 3, 1], [0, -3, 2, 2],
    [-2, -2, 0, 3], [-3, 0, -2, -3], [0, -1, -3, -3], [-1, -1, -3, -3], [0, -2, 1, 3],
    [-1, -2, 1, 3], [-1, -2, 3, 2], [-3, -3, 3, 1], [-2, -2, 1, 3], [-2, -2, 3, 2], [0, -3, -1, 3],
    [-1, -3, -1, 3], [0, -3, 0, 3], [-1, -3, 0, 3], [0, -1, -3, 3], [-1, -1, -3, 3],
    [-2, -3, 0, 3], [-1, -3, -2, 3], [-2, -1, -3, 3], [-3, -3, -1, 3], [0, -2, 2, 3],
    [-1, -2, 2, 3], [0, -3, 1, 3], [-1, -3, 1, 3], [-2, -2, 2, 3], [0, -3, 3, 2], [0, -1, 3, 3],
    [-1, -1, 3, 3], [-3, -1, 0, -4], [-3, -2, 2, 3], [-2, -1, 3, 3], [-3, -3, 1, 3], [0, -4, 0, 3],
    [-2, 0, -1, -4]]

/-- Representations of `1, …, 361` by escalator 72, part 3. -/
def table072_3 : List (List ℤ) :=
  [[-3, -3, 3, 2], [-3, -1, 3, 3], [-1, -1, 0, 4], [0, -1, -1, 4], [-1, -1, -1, 4],
    [-3, -3, -3, 3], [0, -3, 2, 3], [-1, -3, 2, 3], [-1, -1, 1, 4], [-2, -1, 2, -4], [0, -2, 3, 3],
    [-1, -2, 3, 3], [-3, -1, -1, 4], [0, -1, -2, 4], [-2, -2, 3, 3], [-3, -3, 2, 3],
    [-1, -2, 0, 4], [-4, -1, 0, 4], [0, -2, 4, -3], [-3, -2, 3, 3], [-1, -4, 4, -2], [0, -1, 2, 4],
    [-1, -1, 2, 4], [0, -2, 1, 4], [-1, -2, 1, 4], [-2, -1, 2, 4], [-2, -1, 4, 3], [0, 0, -3, -4],
    [-1, 0, -3, -4], [-4, -1, -2, 4], [0, -4, 2, 3], [0, -3, -1, 4], [0, -3, 3, 3], [-1, -3, 3, 3],
    [-1, -3, 0, 4], [-2, -3, -1, 4], [-2, -3, 3, 3], [-2, -3, 0, 4], [-1, -3, -2, 4],
    [0, -2, 2, 4]]

/-- Representations of `1, …, 361` by escalator 72, part 4. -/
def table072_4 : List (List ℤ) :=
  [[-1, -2, 2, 4], [-3, -3, 3, 3], [0, -2, 4, 3], [0, -3, 1, 4], [-1, -3, 1, 4], [-2, -1, -4, -4],
    [-2, -2, 4, 3], [-2, -3, 1, 4], [-3, -2, 2, 4], [-4, -3, 0, 4], [-3, -1, -4, -4],
    [0, -4, -1, 4], [-1, -4, -1, 4], [-4, -3, -2, 4], [0, 0, 0, -5], [0, -4, 0, 4], [-1, -4, 0, 4],
    [0, -1, -4, 4], [-1, -1, -4, 4], [-2, -4, 0, 4], [-3, -4, -1, 4], [0, -3, 2, 4],
    [-1, -3, 2, 4], [0, -2, 3, 4], [-1, -2, 3, 4], [-2, -3, 2, 4], [0, -3, 4, 3], [0, -4, 1, 4],
    [-1, -4, 1, 4], [-1, -1, -1, 5], [-3, -3, 2, 4], [-2, -4, 1, 4], [-3, -2, 3, 4], [0, -1, 4, 4],
    [-1, -1, 4, 4], [-3, -3, 4, 3], [-3, -4, 1, 4], [-2, -1, 4, 4], [0, -1, -2, 5], [-4, -2, 3, 4]]

/-- Representations of `1, …, 361` by escalator 72, part 5. -/
def table072_5 : List (List ℤ) :=
  [[-2, -1, -3, -5], [0, -5, 0, 4], [-3, -1, 4, 4], [-4, -4, 1, 4], [-4, -1, -1, 5],
    [-2, -5, 0, 4], [0, -1, 2, 5], [0, -4, 2, 4], [-1, -4, 2, 4], [-4, -1, 4, 4], [0, -2, 1, 5],
    [-2, -4, 2, 4], [-1, 0, -5, -4], [-5, -1, -1, 5], [0, -4, 4, 3], [0, -2, 4, 4], [-1, -2, 4, 4],
    [-1, -1, -3, 5], [-2, -4, 4, 3], [-2, -2, 4, 4], [0, -3, -1, 5], [-1, -3, -1, 5],
    [0, -3, 0, 5], [-4, -4, 2, 4], [-3, -2, 4, 4], [-3, -1, -3, 5], [0, -2, 2, 5], [-1, -2, 2, 5],
    [0, -1, 3, 5], [-1, -1, 3, 5], [-4, -4, 4, 3], [-4, -2, 4, 4], [0, -3, 1, 5], [-1, -3, 1, 5],
    [-3, -5, -4, 4], [0, -4, 3, 4], [-1, -4, 3, 4], [0, -5, 2, 4], [0, 0, -4, -5], [-2, -4, 3, 4]]

/-- Representations of `1, …, 361` by escalator 72, part 6. -/
def table072_6 : List (List ℤ) :=
  [[0, -3, -3, 5], [0, -3, 4, 4], [-1, -3, 4, 4], [-1, -4, -1, 5], [-3, -4, 3, 4], [-2, -3, 4, 4],
    [0, -4, 0, 5], [-1, -4, 0, 5], [-4, -3, 1, 5], [-3, -3, -3, 5], [-3, -3, 4, 4], [-4, -4, 3, 4],
    [-1, -4, 5, -4], [-5, -1, 3, 5], [-2, -3, 2, 5], [0, -2, 5, 4], [0, -1, -5, -5],
    [-4, -3, 4, 4], [0, -4, 1, 5], [-1, -4, 1, 5], [-2, -1, -5, -5], [0, -1, 2, -6],
    [-2, -4, 1, 5], [-1, -3, -4, 5], [-3, -2, 5, 4], [-3, -1, -5, -5], [-4, -3, 2, 5],
    [0, -5, 3, 4], [0, -5, -1, 5], [-1, -5, -1, 5], [0, -5, -2, 5], [0, -4, 4, 4], [-1, -4, 4, 4],
    [0, -3, -4, -6], [0, -5, 0, 5], [-2, -4, 4, 4], [0, -3, 3, 5], [-1, -3, 3, 5], [0, -4, 2, 5],
    [-1, -4, 2, 5]]

/-- Representations of `1, …, 361` by escalator 72, part 7. -/
def table072_7 : List (List ℤ) :=
  [[-3, -4, 4, 4], [-1, -5, -3, 5], [0, -2, 4, 5], [-1, -2, 4, 5], [-1, -3, 5, 4], [-3, -3, 3, 5],
    [-2, -2, 4, 5], [-4, -4, 4, 4], [0, -5, 1, 5], [-1, -5, 1, 5], [-4, -5, 0, 5], [-3, -2, 4, 5],
    [-2, -5, 1, 5], [-1, -5, 5, 3], [-4, -4, 2, 5], [-5, -5, -2, 5], [0, -1, 5, 5], [-1, -1, 5, 5],
    [0, -5, -4, 5], [-5, -5, 0, 5], [-2, -1, 5, 5], [-5, -3, 3, 5], [-2, -5, -4, 5],
    [-5, -4, 2, 5], [-4, -5, 1, 5], [0, -5, 4, 4], [0, -4, 3, 5], [-1, -4, 3, 5], [-5, -3, 5, 4],
    [-2, -5, 4, 4], [0, -5, 2, 5], [-1, -5, 2, 5], [-4, -1, 5, 5], [-5, -5, 1, 5], [-2, -5, 2, 5],
    [0, -4, 5, 4], [-1, -4, 5, 4], [-5, -5, 5, 3], [0, 0, -6, -5], [-3, -5, 2, 5]]

/-- Representations of `1, …, 361` by escalator 72, part 8. -/
def table072_8 : List (List ℤ) :=
  [[-5, -1, -3, 6], [-5, -1, 5, 5], [0, -2, 5, 5], [-1, -2, 5, 5], [0, -5, -5, 5], [-1, -5, -5, 5],
    [-2, -2, 5, 5], [0, -4, -1, 6], [-2, -5, -5, 5], [-4, -1, 4, -6], [-5, -5, 4, 4],
    [-3, -2, 5, 5], [-1, -4, 0, 6], [-3, -5, -5, 5], [-1, -3, 2, 6], [-5, -5, 2, 5],
    [-3, -4, -1, 6], [0, -1, 4, 6], [-4, -2, 5, 5], [0, -6, 6, 2], [0, -5, 3, 5], [-1, -5, 3, 5],
    [0, -4, 4, 5], [-1, -4, 4, 5], [-2, -5, 3, 5], [0, -3, -4, 6], [-2, -4, 4, 5], [-5, -2, 5, 5],
    [-5, -3, -3, 6], [-3, -5, 3, 5], [-2, -6, 2, 5], [0, -5, 5, 4], [0, -3, 5, 5], [-1, -3, 5, 5],
    [-3, -3, -4, 6], [-2, -5, 5, 4], [-2, -3, 5, 5], [0, -5, -2, 6], [-4, -4, 4, 5], [0, -3, 3, 6]]

/-- Representations of `1, …, 361` by escalator 72, part 9. -/
def table072_9 : List (List ℤ) :=
  [[-3, -5, 5, 4]]

/-- Representations of `1, …, 361` by escalator 72. -/
def table072 : List (List ℤ) :=
  table072_0 ++ table072_1 ++ table072_2 ++ table072_3 ++ table072_4 ++ table072_5 ++ table072_6 ++
    table072_7 ++ table072_8 ++ table072_9

/-- Escalator 72 represents every positive integer. -/
theorem reps_escalator4_072 (T : TernaryFacts) (X : HardFacts) {n : ℕ} (hn : 0 < n) :
    Represents (ofList 4 escalator4_072) n := by
  by_cases hs : n ≤ table072.length
  · exact reps_of_table (by decide +kernel) hn hs
  have hs' : 362 ≤ n := by
    have : table072.length = 361 := by decide +kernel
    omega
  have hco := fun s => reps_of_sevenCoset (L := escalator4_072) (n := n) (s := s) 45 1 1
    escalator4_072_coset (by decide)
  have h12 : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 12
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 2 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))
  · by_cases h16 : n % 16 = 14
    · obtain ⟨a, b, c, h⟩ := reps_three_iff.mp (T.reps_1_25 (n / 2 - 180) (by omega)
        (not_inExc_of_mod (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)))
      rw [evalQ_1_25] at h
      refine ⟨![-2 * b + c, -a - c + 2, -c + 4 * 2, -c - 2 * 2], ?_⟩
      rw [escalator4_072_sub]
      have hc : ((n / 2 - 180 : ℕ) : ℤ) * 2 + 360 = n := by omega
      linear_combination 2 * h + hc
    · obtain ⟨a, b, c, h⟩ := reps_three_iff.mp (T.reps_1_25 (n / 2) (by omega)
        (not_inExc_of_mod (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)))
      rw [evalQ_1_25] at h
      refine ⟨![-2 * b + c, -a - c + 0, -c + 4 * 0, -c - 2 * 0], ?_⟩
      rw [escalator4_072_sub]
      have hc : ((n / 2 : ℕ) : ℤ) * 2 = n := by omega
      linear_combination 2 * h + hc
  · exact hco 1 (reps_formF_seven_mul X (by omega) (by omega) (by omega) (by omega))

end MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard
