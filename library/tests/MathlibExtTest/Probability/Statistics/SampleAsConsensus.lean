/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.SampleAsConsensus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for one sample against the best consensus

* One answer: every risk is `0`.
* Two answers at distance `1` with probabilities `1/4` and `3/4`: the best risk is `1/4`, a sample
  has mean risk `3/8 ≤ 1/2`, and the most central of `m + 1` samples has risk at least `3/4` with
  probability at most `2^{-(m+1)}`.
* The distance that is `0` between equal answers and `1` otherwise: the risk of `a` is `1 - p(a)`
  and the mean risk of a sample is `1 - ∑ p²`.
* The star with `2` and `3` answers: the best risk is `1`, and a sample has mean risk `1` and
  `4/3`.

Every hypothesis of the statements is proved.
-/

open Finset MathlibExt.Probability.Statistics.SampleAsConsensus

namespace MathlibExtTest.Probability.Statistics.SampleAsConsensus

/-- **One answer.** With one answer and the zero distance every risk is `0`. -/
theorem one_answer :
    risk (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => 0) 0 = 0 ∧
      ∑ a : Fin 1, (1 : ℝ) * risk (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => 0) a = 0 := by
  simp [risk]

/-- The distance on two answers: `1` between the two, `0` on the diagonal. -/
def twoDist (a b : Fin 2) : ℝ := if a = b then 0 else 1

/-- The law `(1/4, 3/4)` on two answers. -/
noncomputable def twoLaw : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- The law on two answers is nonnegative. -/
theorem twoLaw_nonneg (y : Fin 2) : 0 ≤ twoLaw y := by
  fin_cases y <;> norm_num [twoLaw]

/-- The law on two answers sums to `1`. -/
theorem twoLaw_sum : ∑ y, twoLaw y = 1 := by
  norm_num [twoLaw, Fin.sum_univ_two]

/-- The distance on two answers is symmetric. -/
theorem twoDist_symm (a b : Fin 2) : twoDist a b = twoDist b a := by
  unfold twoDist
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

/-- The distance on two answers satisfies the triangle inequality. -/
theorem twoDist_triangle (a b c : Fin 2) : twoDist a c ≤ twoDist a b + twoDist b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [twoDist]

/-- The risks of the two answers are `3/4` and `1/4`. -/
theorem risk_two (a : Fin 2) : risk twoLaw twoDist a = ![3 / 4, 1 / 4] a := by
  fin_cases a <;> norm_num [risk, twoLaw, twoDist, Fin.sum_univ_two]

/-- **Two answers.** The second answer is best, with risk `1/4`; a sample has mean risk `3/8`, at
most twice `1/4`; and the most central of `m + 1` samples has risk at least `3/4` with probability
at most `2^{-(m+1)}`. -/
theorem two_answers (m : ℕ) :
    (∀ a, risk twoLaw twoDist 1 ≤ risk twoLaw twoDist a) ∧
      ∑ a, twoLaw a * risk twoLaw twoDist a = 3 / 8 ∧
      ∑ a, twoLaw a * risk twoLaw twoDist a ≤ 2 * risk twoLaw twoDist 1 ∧
      ∑ a : Fin (m + 1) → Fin 2, (∏ k, twoLaw (a k)) *
        (if 3 * risk twoLaw twoDist 1 ≤ bestRisk twoLaw twoDist a then 1 else 0) ≤
          (1 / 2) ^ (m + 1) := by
  have hbest : ∀ a, risk twoLaw twoDist 1 ≤ risk twoLaw twoDist a := fun a => by
    rw [risk_two, risk_two]
    fin_cases a <;> norm_num
  obtain ⟨hup, -⟩ := sample_risk twoLaw_nonneg twoLaw_sum
  obtain ⟨-, -, -, htail⟩ := best_of_samples (d := twoDist) twoLaw_nonneg twoLaw_sum
  refine ⟨hbest, ?_, hup twoDist_symm twoDist_triangle 1,
    htail twoDist_symm twoDist_triangle 1 hbest (by rw [risk_two]; norm_num) m⟩
  simp only [Fin.sum_univ_two, risk_two]
  norm_num [twoLaw]

/-- **The `0`-`1` distance.** For a law `p`, the risk of `a` is `1 - p(a)` and a sample has mean
risk `1 - ∑ p²`. -/
theorem zero_one_distance {Y : Type*} [Fintype Y] [DecidableEq Y] {p : Y → ℝ}
    (hp1 : ∑ y, p y = 1) :
    (∀ a, risk p (fun a b => if a = b then 0 else 1) a = 1 - p a) ∧
      ∑ a, p a * risk p (fun a b => if a = b then 0 else 1) a = 1 - ∑ a, p a ^ 2 := by
  have h : ∀ a, risk p (fun a b => if a = b then 0 else 1) a = 1 - p a := fun a => by
    have e : ∀ y, p y * (if a = y then (0 : ℝ) else 1) = p y - if a = y then p y else 0 :=
      fun y => by split_ifs <;> ring
    simp only [risk, e, sum_sub_distrib, hp1, sum_ite_eq, mem_univ, ↓reduceIte]
  refine ⟨h, ?_⟩
  simp only [h, mul_sub, mul_one, sum_sub_distrib, hp1, sq]

/-- **The star with `2` and `3` answers.** The best risk is `1`, at the centre, and a sample has
mean risk `1` and `4/3`. -/
theorem star_two_three :
    risk (starLaw 2) (starDist 2) none = 1 ∧
      ∑ a, starLaw 2 a * risk (starLaw 2) (starDist 2) a = 1 ∧
      risk (starLaw 3) (starDist 3) none = 1 ∧
      ∑ a, starLaw 3 a * risk (starLaw 3) (starDist 3) a = 4 / 3 := by
  obtain ⟨-, -, h, -⟩ := two_is_sharp
  obtain ⟨-, h2, e2⟩ := h 2 le_rfl
  obtain ⟨-, h3, e3⟩ := h 3 (by norm_num)
  refine ⟨h2, ?_, h3, ?_⟩
  · rw [e2]
    norm_num
  · rw [e3]
    norm_num

end MathlibExtTest.Probability.Statistics.SampleAsConsensus
