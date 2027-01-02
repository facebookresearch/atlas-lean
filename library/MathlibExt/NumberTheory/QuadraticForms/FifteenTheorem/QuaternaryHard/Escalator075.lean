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
# The fifteen theorem: the hard quaternary escalator number 75

The escalator
`[[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 4, 0], [0, 0, 0, 7]]`
(determinant 49) is `f ⊥ ⟨7⟩` with `f = x² + 2 y² + 2 y z + 4 z²`. By Kaplansky's theorem
`QuaternaryHard.reps_formF`, it represents `n` as soon as `n - 7 t²` is positive, not of the form
`7 ^ (2 a + 1) (7 b + 3, 5, 6)` and not congruent to `7` or `10` modulo `12`. For `n ≥ 253` with
`49 ∤ n` such a `t < 7` exists and depends only on `n` modulo `588`; it is found and checked by
computation, and `n - 7 t² ≥ 253 - 7 * 36 = 1` is positive. (For `n = 7` there is no such `t`.)
Multiples of `49` reduce to smaller numbers, and the values below `253` are checked from a table.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard

lemma escalator4_075_sub (a b c t : ℤ) :
    evalQ (ofList 4 escalator4_075) ![a, b, -c, t] =
      a ^ 2 + 2 * b ^ 2 + 2 * b * c + 4 * c ^ 2 + 7 * t ^ 2 := by
  simp [evalQ, ofList, escalator4_075, Fin.sum_univ_four]
  ring

/-- For `n ≡ r (mod 588)`, the number `n - 7 t²` is neither of the form
`7 ^ (2 a + 1) (7 b + 3, 5, 6)` nor congruent to `7` or `10` modulo `12`. -/
def ok075 (r t : ℕ) : Bool :=
  ((r : ℤ) - 7 * (t * t)) % 49 != 0 && ((r : ℤ) - 7 * (t * t)) % 49 != 21 &&
    ((r : ℤ) - 7 * (t * t)) % 49 != 35 && ((r : ℤ) - 7 * (t * t)) % 49 != 42 &&
    ((r : ℤ) - 7 * (t * t)) % 12 != 7 && ((r : ℤ) - 7 * (t * t)) % 12 != 10

/-- The least `t < 7` with `ok075 r t`, if any. -/
def strat075 (r : ℕ) : ℕ := ((List.range 7).find? (ok075 r)).getD 0

lemma strat075_spec :
    (List.range 588).all (fun r => r % 49 == 0 || (ok075 r (strat075 r) && strat075 r < 7)) =
      true := by
  decide +kernel

/-- Representations of `1, …, 252` by escalator 75, part 0. -/
def table075_0 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [-1, -1, 0, 0], [0, 0, -1, 0], [-1, 0, -1, 0], [-2, -1, 0, 0],
    [0, 0, 0, -1], [-1, 0, 0, -1], [0, -1, 0, -1], [-1, -1, 0, -1], [0, 0, -1, -1],
    [-1, 0, -1, -1], [-2, -1, 0, -1], [0, -1, -2, 0], [0, -1, 1, -1], [-1, -1, 1, -1],
    [-1, 0, -2, 0], [-2, -1, -2, 0], [-2, -2, 0, -1], [-2, 0, -2, 0], [0, -1, -2, -1],
    [0, -1, 2, 0], [0, 0, -2, -1], [-1, 0, -2, -1], [-2, -1, -2, -1], [-2, -1, 2, 0],
    [-2, 0, -2, -1], [0, 0, 0, -2], [-1, 0, 0, -2], [0, -1, 0, -2], [-1, -1, 0, -2],
    [0, 0, -1, -2], [-1, 0, -1, -2], [-2, -1, 0, -2], [0, -3, 1, -1], [0, -2, 0, -2],
    [-1, -2, 0, -2], [-3, -1, 2, -1], [0, -2, 2, -1], [-2, -2, 0, -2]]

/-- Representations of `1, …, 252` by escalator 75, part 1. -/
def table075_1 : List (List ℤ) :=
  [[-3, 0, -1, -2], [0, -1, -2, -2], [-1, -1, -2, -2], [0, 0, -2, -2], [-1, 0, -2, -2],
    [-2, -1, -2, -2], [-2, 0, -3, -1], [-2, 0, -2, -2], [-7, 0, 0, 0], [0, -1, 2, -2],
    [-1, -1, 2, -2], [-1, -1, 3, -1], [0, -3, 2, -1], [-2, -1, 2, -2], [-2, -1, 3, -1],
    [0, -2, 3, 0], [-1, -2, 3, 0], [0, -1, -4, 0], [-3, -1, 2, -2], [0, -2, 2, -2],
    [-1, -2, 2, -2], [-3, -3, 2, -1], [0, 0, 0, -3], [-2, -2, 2, -2], [0, -1, 0, -3],
    [-1, -1, 0, -3], [0, 0, -1, -3], [-1, 0, -1, -3], [-2, -1, 0, -3], [-7, -1, -2, -1],
    [0, -2, 0, -3], [-3, 0, 0, -3], [-1, -3, 3, 0], [-3, -1, 0, -3], [-2, -2, 0, -3],
    [-3, 0, -1, -3], [0, -1, -2, -3], [-1, -1, -2, -3], [0, 0, -2, -3], [-1, 0, -2, -3]]

/-- Representations of `1, …, 252` by escalator 75, part 2. -/
def table075_2 : List (List ℤ) :=
  [[0, -3, 0, -3], [-1, -3, 0, -3], [-2, 0, -2, -3], [0, -2, 3, -2], [0, -1, 2, -3],
    [-1, -1, 2, -3], [-1, -1, -4, -2], [-3, 0, -2, -3], [-2, -1, 2, -3], [-3, -3, 0, -3],
    [0, -3, 1, -3], [-1, -3, 1, -3], [-3, -2, 3, -2], [-3, -1, 2, -3], [0, -2, 2, -3],
    [-1, -2, 2, -3], [-3, -2, 4, 0], [0, -7, 0, 0], [0, 0, -3, -3], [-1, 0, -3, -3],
    [-1, -3, 3, -2], [0, -1, 4, -2], [-2, 0, -3, -3], [-3, -2, 2, -3], [0, -7, 0, -1],
    [0, -3, 4, 0], [0, -1, 3, -3], [-1, -1, 3, -3], [0, -3, 2, -3], [-1, -3, 2, -3],
    [-2, -1, 3, -3], [0, 0, 0, -4], [-2, -3, 2, -3], [0, -1, 0, -4], [-1, -1, 0, -4],
    [-3, -1, 3, -3], [-1, 0, -1, -4], [-3, -3, 2, -3], [0, -2, 3, -3], [-1, -2, 3, -3]]

/-- Representations of `1, …, 252` by escalator 75, part 3. -/
def table075_3 : List (List ℤ) :=
  [[-3, 0, 0, -4], [-1, -1, -4, -3], [-2, -2, 3, -3], [-2, -2, 0, -4], [-3, 0, -1, -4],
    [0, -1, -2, -4], [0, 0, -4, -3], [-3, -2, 3, -3], [-1, 0, -2, -4], [0, -3, 0, -4],
    [-1, -3, 0, -4], [-2, 0, -2, -4], [0, -3, -6, -1], [0, -1, 2, -4], [0, -3, 3, -3],
    [-1, -3, 3, -3], [0, -1, 4, -3], [-2, -1, 2, -4], [-2, -3, 3, -3], [0, -3, 1, -4],
    [-1, -3, 1, -4], [-4, -1, -2, -4], [-3, -1, 2, -4], [-3, -3, 3, -3], [-1, -4, 0, -4],
    [-4, -3, 0, -4], [-7, -7, 0, 0], [0, 0, -3, -4], [-1, 0, -3, -4], [-4, -1, 2, -4],
    [0, -2, 4, -3], [-2, 0, -3, -4], [-3, -4, 0, -4], [0, -5, 4, 0], [0, -4, 3, -3],
    [0, -1, 3, -4], [-1, -1, 3, -4], [0, -3, 2, -4], [-1, -3, 2, -4], [-2, -1, 3, -4]]

/-- Representations of `1, …, 252` by escalator 75, part 4. -/
def table075_4 : List (List ℤ) :=
  [[0, -5, 4, -1], [-2, -3, 2, -4], [0, 0, -5, -3], [-4, 0, -3, -4], [-3, -1, 3, -4],
    [-2, -5, 0, -4], [-3, -3, 2, -4], [0, -2, 3, -4], [-1, -2, 3, -4], [0, -1, -4, -4],
    [-1, -1, -4, -4], [-2, -2, 3, -4], [-2, -3, 4, -3], [-2, -1, -4, -4], [0, 0, 0, -5],
    [0, 0, -4, -4], [-1, 0, -4, -4], [-3, -3, 4, -3], [-3, -1, -4, -4], [-2, 0, -4, -4],
    [-2, -1, 0, -5], [0, -5, 4, -2], [0, -2, 0, -5], [0, -3, 3, -4], [-3, 0, -4, -4],
    [0, -1, 4, -4], [-1, -1, 4, -4], [-2, -3, 3, -4], [0, -1, -2, -5], [-2, -1, 4, -4],
    [0, -4, 4, -3], [-4, 0, -4, -4], [-3, -3, 3, -4], [-1, -3, 0, -5], [-3, -1, 4, -4],
    [0, 0, -7, 0], [0, -1, 2, -5], [-1, -1, 2, -5], [-4, -2, 0, -5], [0, -2, 4, -4]]

/-- Representations of `1, …, 252` by escalator 75, part 5. -/
def table075_5 : List (List ℤ) :=
  [[-1, -2, 4, -4], [-4, -1, 4, -4], [0, -3, 1, -5], [0, -4, 3, -4], [-1, -4, 3, -4],
    [-3, -1, 2, -5], [-4, -4, 4, -3], [-2, -4, 3, -4], [-3, -2, 4, -4], [0, -7, 0, -4],
    [0, 0, -3, -5], [-1, 0, -3, -5], [-3, -4, 3, -4], [-5, -1, -2, -5], [-2, 0, -3, -5],
    [-4, -2, 4, -4], [0, -5, 4, -3], [0, -3, 4, -4], [-1, -3, 4, -4], [-4, -4, 3, -4],
    [0, -3, 2, -5], [-2, -3, 4, -4], [-2, -1, 3, -5], [0, -1, 5, -4], [0, -5, 0, -5],
    [-1, -5, 0, -5], [-3, -3, 4, -4], [-3, -1, 3, -5], [-2, -5, 0, -5], [-3, -3, 2, -5],
    [0, -2, 3, -5], [-1, -2, 3, -5], [0, -1, -4, -5], [-4, -3, 4, -4], [-2, -2, 3, -5],
    [-5, 0, -3, -5], [-2, -1, -4, -5], [0, -3, -6, -4], [0, 0, -4, -5], [0, -4, 4, -4]]

/-- Representations of `1, …, 252` by escalator 75, part 6. -/
def table075_6 : List (List ℤ) :=
  [[-1, -4, 4, -4], [-3, -1, -4, -5], [-2, 0, -4, -5], [-2, -4, 4, -4], [-7, 0, -7, 0],
    [-5, -3, 2, -5], [0, -3, 3, -5], [-3, 0, -4, -5], [-3, -4, 4, -4], [-1, -1, 4, -5],
    [-2, -3, 3, -5], [0, 0, 0, -6]]

/-- Representations of `1, …, 252` by escalator 75. -/
def table075 : List (List ℤ) :=
  table075_0 ++ table075_1 ++ table075_2 ++ table075_3 ++ table075_4 ++ table075_5 ++ table075_6

/-- Escalator 75 represents every positive integer. -/
theorem reps_escalator4_075 (X : HardFacts) {n : ℕ} (hn : 0 < n) :
    Represents (ofList 4 escalator4_075) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hs : n ≤ table075.length
  · exact reps_of_table (by decide +kernel) hn hs
  have hs' : 253 ≤ n := by
    have : table075.length = 252 := by decide +kernel
    omega
  by_cases h49 : 49 ∣ n
  · obtain ⟨m, rfl⟩ := h49
    have := Represents.sq_mul (ih m (by omega) (by omega)) 7
    push_cast
    convert this using 2
    ring
  have hr := List.all_eq_true.mp strat075_spec (n % 588) (List.mem_range.mpr (Nat.mod_lt _ (by
    norm_num)))
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with hr | ⟨hok, ht⟩
  · omega
  generalize strat075 (n % 588) = t at hok ht
  simp only [ok075, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  have ht2 : (t : ℤ) * t ≤ 36 := by
    have : (t : ℤ) ≤ 6 := by omega
    nlinarith
  have hf := reps_formF X (N := (n : ℤ) - 7 * (t * t)) (by omega)
    (not_inExc_seven_of_int (by omega) (by omega) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  obtain ⟨a, b, c, h⟩ := reps_three_iff.mp hf
  rw [evalQ_formF] at h
  refine ⟨![a, b, -c, t], ?_⟩
  rw [escalator4_075_sub]
  linear_combination h

end MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard
