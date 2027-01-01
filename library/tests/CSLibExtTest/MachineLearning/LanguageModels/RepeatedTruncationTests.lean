/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.RepeatedTruncation
import Mathlib.Tactic.IntervalCases

/-!
# Tests for repeated truncation

* `keptCount_eq`: the number of kept answers from its defining property.
* `one_answer`: with one answer and `0 < p ≤ 1`, every round keeps it.
* `example_counts`: for the probabilities `(4, 3, 2, 1)/10`, the numbers of answers are
  `4, 2, 1` for `p = 1/2`, `4, 3, 2` for `p = 3/4`, `4, 3` for `p = 9/10`, and `4` for `p = 1`,
  where nothing is removed; after one round at `p = 1/2` the law is `(4/7, 3/7)`, and after two
  rounds the kept probability `2/5` is at least `(1/2)^2`.
* `equal_probabilities`: ten answers of probability `1/10` at `p = 9/10` leave nine answers, so
  the bound `9` is attained.
* `one_answer_removed_each_round`: for `(2, 1, 1, 1)/5` and `p = 2/3`, the numbers of answers are
  `4, 3, 2, 1`: nothing changes only after `n - 1 = 3` rounds.
* `few_answers`: starting with `n ≥ 1` positive probabilities in nonincreasing order, after `n - 1`
  rounds at most `9` answers are left for `p = 9/10`, at most `19` for `p = 19/20`, and one for `0 <
  p ≤ 1/2`.
-/

open Finset Cslib.MachineLearning.LanguageModels.RepeatedTruncation

namespace CSLibExtTest.MachineLearning.LanguageModels.RepeatedTruncation

theorem keptCount_eq {p : ℝ} {r : ℕ → ℝ} {k J : ℕ} (hJ : p * headMass r k ≤ headMass r J)
    (hlt : ∀ j < J, headMass r j < p * headMass r k) : keptCount p r k = J := by
  apply le_antisymm (Nat.sInf_le hJ)
  apply le_csInf ⟨J, hJ⟩
  intro b hb
  by_contra h
  exact absurd hb (not_le.2 (hlt b (not_le.1 h)))

theorem one_answer {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (t : ℕ) :
    (rounds p (fun i => if i = 0 then 1 else 0) 1 t).1 = 1 := by
  have h := (truncation_rounds (q := fun i => if i = 0 then (1 : ℝ) else 0) (n := 1)
    (fun i hi => by simp [show i = 0 by omega]) le_rfl hp hp1).2.2.1
  induction t with
  | zero => rfl
  | succ t ih =>
    have := h t
    omega

-- The probabilities `(4, 3, 2, 1)/10`.
noncomputable def ex (i : ℕ) : ℝ := if i < 4 then (4 - (i : ℝ)) / 10 else 0

theorem ex_pos : ∀ i < 4, 0 < ex i := by
  intro i hi
  interval_cases i <;> norm_num [ex]

theorem ex_sorted : ∀ i j, i ≤ j → j < 4 → ex j ≤ ex i := by
  intro i j hij hj
  have hi : i < 4 := lt_of_le_of_lt hij hj
  simp only [ex, hj, hi, ↓reduceIte]
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  linarith

theorem ex_mass : headMass ex 0 = 0 ∧ headMass ex 1 = 2 / 5 ∧ headMass ex 2 = 7 / 10 ∧
    headMass ex 3 = 9 / 10 ∧ headMass ex 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [headMass, sum_range_succ, ex] <;> norm_num

theorem example_counts :
    (rounds (1 / 2) ex 4 1).1 = 2 ∧ (rounds (1 / 2) ex 4 2).1 = 1 ∧
      (rounds (1 / 2) ex 4 3).1 = 1 ∧
    (rounds (3 / 4) ex 4 1).1 = 3 ∧ (rounds (3 / 4) ex 4 2).1 = 2 ∧
      (rounds (3 / 4) ex 4 3).1 = 2 ∧
    (rounds (9 / 10) ex 4 1).1 = 3 ∧ (rounds (9 / 10) ex 4 2).1 = 3 ∧
    (rounds 1 ex 4 1).1 = 4 ∧
    (rounds (1 / 2) ex 4 1).2 0 = 4 / 7 ∧ (rounds (1 / 2) ex 4 1).2 1 = 3 / 7 ∧
      (rounds (1 / 2) ex 4 1).2 2 = 0 ∧
    (1 / 2 : ℝ) ^ 2 ≤ headMass ex (rounds (1 / 2) ex 4 2).1 := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := ex_mass
  have T := fun (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) =>
    truncation_rounds (q := ex) (n := 4) ex_pos (by norm_num) hp hp1
  have c12 := (T (1 / 2) (by norm_num) (by norm_num)).2.1
  have c34 := (T (3 / 4) (by norm_num) (by norm_num)).2.1
  have c910 := (T (9 / 10) (by norm_num) (by norm_num)).2.1
  have c1 := (T 1 (by norm_num) (by norm_num)).2.1
  have k12a : (rounds (1 / 2) ex 4 1).1 = 2 := by
    rw [c12 0]
    refine keptCount_eq (by simp only [rounds, m4, m2]; norm_num) fun j hj => ?_
    simp only [rounds, m4]
    interval_cases j <;> simp only [m0, m1] <;> norm_num
  have k12b : (rounds (1 / 2) ex 4 2).1 = 1 := by
    rw [c12 1, k12a]
    refine keptCount_eq (by simp only [m2, m1]; norm_num) fun j hj => ?_
    interval_cases j
    simp only [m0, m2]
    norm_num
  have k12c : (rounds (1 / 2) ex 4 3).1 = 1 := by
    rw [c12 2, k12b]
    refine keptCount_eq (by simp only [m1]; norm_num) fun j hj => ?_
    interval_cases j
    simp only [m0, m1]
    norm_num
  have k34a : (rounds (3 / 4) ex 4 1).1 = 3 := by
    rw [c34 0]
    refine keptCount_eq (by simp only [rounds, m4, m3]; norm_num) fun j hj => ?_
    simp only [rounds, m4]
    interval_cases j <;> simp only [m0, m1, m2] <;> norm_num
  have k34b : (rounds (3 / 4) ex 4 2).1 = 2 := by
    rw [c34 1, k34a]
    refine keptCount_eq (by simp only [m3, m2]; norm_num) fun j hj => ?_
    interval_cases j <;> simp only [m0, m1, m3] <;> norm_num
  have k34c : (rounds (3 / 4) ex 4 3).1 = 2 := by
    rw [c34 2, k34b]
    refine keptCount_eq (by simp only [m2]; norm_num) fun j hj => ?_
    interval_cases j <;> simp only [m0, m1, m2] <;> norm_num
  have k910a : (rounds (9 / 10) ex 4 1).1 = 3 := by
    rw [c910 0]
    refine keptCount_eq (by simp only [rounds, m4, m3]; norm_num) fun j hj => ?_
    simp only [rounds, m4]
    interval_cases j <;> simp only [m0, m1, m2] <;> norm_num
  have k910b : (rounds (9 / 10) ex 4 2).1 = 3 := by
    rw [c910 1, k910a]
    refine keptCount_eq (by simp only [m3]; norm_num) fun j hj => ?_
    interval_cases j <;> simp only [m0, m1, m2, m3] <;> norm_num
  have k1a : (rounds 1 ex 4 1).1 = 4 := by
    rw [c1 0]
    refine keptCount_eq (by simp only [rounds, m4]; norm_num) fun j hj => ?_
    simp only [rounds, m4]
    interval_cases j <;> simp only [m0, m1, m2, m3] <;> norm_num
  have law := (T (1 / 2) (by norm_num) (by norm_num)).1 0
  have mass := (T (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2 m4 2
  refine ⟨k12a, k12b, k12c, k34a, k34b, k34c, k910a, k910b, k1a, ?_, ?_, ?_, mass⟩
  · rw [law, k12a, m2]
    norm_num [ex]
  · rw [law, k12a, m2]
    norm_num [ex]
  · rw [law, k12a]
    norm_num

-- Ten answers of probability `1/10`.
noncomputable def uniformTen (i : ℕ) : ℝ := if i < 10 then 1 / 10 else 0

theorem uniformTen_mass {j : ℕ} (hj : j ≤ 10) : headMass uniformTen j = j / 10 := by
  unfold headMass
  rw [sum_congr rfl fun i hi => show uniformTen i = 1 / 10 by
    simp [uniformTen, show i < 10 by have := mem_range.1 hi; omega]]
  simp [div_eq_mul_inv]

theorem equal_probabilities :
    (rounds (9 / 10) uniformTen 10 1).1 = 9 ∧ (rounds (9 / 10) uniformTen 10 2).1 = 9 := by
  have T := truncation_rounds (q := uniformTen) (n := 10) (p := 9 / 10)
    (fun i hi => by simp [uniformTen, hi]) (by norm_num) (by norm_num) (by norm_num)
  have c := T.2.1
  have k1 : (rounds (9 / 10) uniformTen 10 1).1 = 9 := by
    rw [c 0]
    refine keptCount_eq ?_ fun j hj => ?_
    · simp only [rounds]
      rw [uniformTen_mass le_rfl, uniformTen_mass (by norm_num)]
      norm_num
    · simp only [rounds]
      rw [uniformTen_mass le_rfl, uniformTen_mass (j := j) (by omega)]
      have : (j : ℝ) ≤ 8 := by exact_mod_cast (by omega : j ≤ 8)
      linarith
  refine ⟨k1, ?_⟩
  rw [c 1, k1]
  refine keptCount_eq ?_ fun j hj => ?_
  · rw [uniformTen_mass (by norm_num)]
    norm_num
  · rw [uniformTen_mass (j := 9) (by norm_num), uniformTen_mass (j := j) (by omega)]
    have : (j : ℝ) ≤ 8 := by exact_mod_cast (by omega : j ≤ 8)
    linarith

-- The probabilities `(2, 1, 1, 1)/5`.
noncomputable def slow (i : ℕ) : ℝ := if i = 0 then 2 / 5 else if i < 4 then 1 / 5 else 0

theorem one_answer_removed_each_round :
    (rounds (2 / 3) slow 4 1).1 = 3 ∧ (rounds (2 / 3) slow 4 2).1 = 2 ∧
      (rounds (2 / 3) slow 4 3).1 = 1 ∧ (rounds (2 / 3) slow 4 4).1 = 1 := by
  have hpos : ∀ i < 4, 0 < slow i := by
    intro i hi
    interval_cases i <;> norm_num [slow]
  have m : headMass slow 0 = 0 ∧ headMass slow 1 = 2 / 5 ∧ headMass slow 2 = 3 / 5 ∧
      headMass slow 3 = 4 / 5 ∧ headMass slow 4 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [headMass, sum_range_succ, slow] <;> norm_num
  obtain ⟨m0, m1, m2, m3, m4⟩ := m
  have c := (truncation_rounds (q := slow) (n := 4) (p := 2 / 3) hpos (by norm_num)
    (by norm_num) (by norm_num)).2.1
  have k1 : (rounds (2 / 3) slow 4 1).1 = 3 := by
    rw [c 0]
    refine keptCount_eq (by simp only [rounds, m4, m3]; norm_num) fun j hj => ?_
    simp only [rounds, m4]
    interval_cases j <;> simp only [m0, m1, m2] <;> norm_num
  have k2 : (rounds (2 / 3) slow 4 2).1 = 2 := by
    rw [c 1, k1]
    refine keptCount_eq (by simp only [m3, m2]; norm_num) fun j hj => ?_
    interval_cases j <;> simp only [m0, m1, m3] <;> norm_num
  have k3 : (rounds (2 / 3) slow 4 3).1 = 1 := by
    rw [c 2, k2]
    refine keptCount_eq (by simp only [m2, m1]; norm_num) fun j hj => ?_
    interval_cases j
    simp only [m0, m2]
    norm_num
  refine ⟨k1, k2, k3, ?_⟩
  rw [c 3, k3]
  refine keptCount_eq (by simp only [m1]; norm_num) fun j hj => ?_
  interval_cases j
  simp only [m0, m1]
  norm_num

theorem few_answers {q : ℕ → ℝ} {n : ℕ} (hpos : ∀ i < n, 0 < q i)
    (hq : ∀ i j, i ≤ j → j < n → q j ≤ q i) (hn : 1 ≤ n) {t : ℕ} (ht : n - 1 ≤ t) :
    (rounds (9 / 10) q n t).1 ≤ 9 ∧ (rounds (19 / 20) q n t).1 ≤ 19 ∧
    ∀ {p : ℝ}, 0 < p → p ≤ 1 / 2 → (rounds p q n t).1 = 1 := by
  refine ⟨?_, ?_, fun {p} hp hp2 => ?_⟩
  · have h := (few_answers_left hpos hq hn (p := 9 / 10) (by norm_num) (by norm_num)).2.1 t ht
    have : ((rounds (9 / 10) q n t).1 : ℝ) < 10 := by linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  · have h := (few_answers_left hpos hq hn (p := 19 / 20) (by norm_num) (by norm_num)).2.1 t ht
    have : ((rounds (19 / 20) q n t).1 : ℝ) < 20 := by linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  · have h := (few_answers_left hpos hq hn hp (by linarith)).2.1 t ht
    have hge : 1 ≤ (rounds p q n t).1 := by
      rcases t with _ | t
      · exact hn
      · exact ((truncation_rounds hpos hn hp (by linarith)).2.2.1 t).1
    have h2 : ((rounds p q n t).1 : ℝ) < 2 := by
      have h1 : (1 : ℝ) / 2 ≤ 1 - p := by linarith
      have h0 : (0 : ℝ) ≤ (rounds p q n t).1 := Nat.cast_nonneg _
      nlinarith
    have : (rounds p q n t).1 < 2 := by exact_mod_cast h2
    omega

end CSLibExtTest.MachineLearning.LanguageModels.RepeatedTruncation
