/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.SchoolChoiceLotteries
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for school-choice lotteries

Two students, `0` and `1`, and two schools, `0` and `1`, each with one seat; both students prefer
school `0`.

* When student `0` has strictly higher priority at both schools, the matching that sends student
  `i` to school `i` is stable, and the swapped matching is not. The fair coin between the two
  matchings induces a random matching that is not ex ante stable, because its support contains the
  swapped matching; the matrix of the stable matching is ex ante stable.
* When the two students have equal priority at both schools, the uniform random matching is
  strongly ex ante stable, while the matrix of a matching is ex ante stable but not strongly so:
  the student sent to school `1` is discriminated against at school `0`.
-/

namespace MathlibExtTest.GameTheory.Matching.SchoolChoiceLotteries

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.SchoolChoiceLotteries

-- Both students prefer school `0` to school `1`.
private def prefer0 : StrictTotalOrder (Fin 2) where
  lt c a := c < a
  irrefl a := lt_irrefl a
  trans h h' := h.trans h'
  total h := lt_or_gt_of_ne h

-- Student `0` has strictly higher priority than student `1` at both schools.
private def strictProblem : Problem (Fin 2) (Fin 2) where
  quota _ := 1
  quota_pos _ := Nat.one_pos
  sum_quota := by simp
  pref _ := prefer0
  priority _ i j := i ≤ j
  priority_total _ i j := le_total i j
  priority_trans _ _ _ _ h h' := h.trans h'

-- The two students have equal priority at both schools.
private def tiedProblem : Problem (Fin 2) (Fin 2) where
  quota _ := 1
  quota_pos _ := Nat.one_pos
  sum_quota := by simp
  pref _ := prefer0
  priority _ _ _ := True
  priority_total _ _ _ := Or.inl trivial
  priority_trans _ _ _ _ _ _ := trivial

-- Student `i` goes to school `i`, and the swapped matching.
private def straight : Fin 2 → Fin 2 := fun i => i

private def swapped : Fin 2 → Fin 2 := Fin.rev

private theorem isMatching_straight (P : Problem (Fin 2) (Fin 2)) (hq : ∀ c, P.quota c = 1) :
    IsMatching P straight := by
  intro c
  rw [hq c]
  fin_cases c <;> decide

private theorem isMatching_swapped (P : Problem (Fin 2) (Fin 2)) (hq : ∀ c, P.quota c = 1) :
    IsMatching P swapped := by
  intro c
  rw [hq c]
  fin_cases c <;> decide

private theorem isStable_straight : IsStable strictProblem straight := by
  intro i j hpref hhigh
  fin_cases i <;> fin_cases j <;>
    simp_all [straight, strictProblem, prefer0, Problem.HigherPriority]

private theorem not_isStable_swapped : ¬ IsStable strictProblem swapped := by
  intro h
  refine h 0 1 ?_ ?_
  · show swapped 1 < swapped 0
    decide
  · simp [strictProblem, Problem.HigherPriority]

-- The fair coin between the two matchings.
private noncomputable def coin (μ : Fin 2 → Fin 2) : ℝ :=
  (if μ = straight then 1 / 2 else 0) + (if μ = swapped then 1 / 2 else 0)

private theorem coin_nonneg (μ : Fin 2 → Fin 2) : 0 ≤ coin μ := by
  unfold coin
  split_ifs <;> norm_num

private theorem isLottery_coin : IsLottery strictProblem coin := by
  refine ⟨coin_nonneg, fun μ hμ => ?_, ?_⟩
  · by_cases h1 : μ = straight
    · exact h1 ▸ isMatching_straight _ fun _ => rfl
    · by_cases h2 : μ = swapped
      · exact h2 ▸ isMatching_swapped _ fun _ => rfl
      · simp [coin, h1, h2] at hμ
  · simp only [coin, Finset.sum_add_distrib, Fintype.sum_ite_eq']
    norm_num

-- The coin induces a random matching.
example : IsRandomMatching strictProblem (induced coin) :=
  isRandomMatching_induced isLottery_coin

-- It is not ex ante stable: its support contains the unstable swapped matching.
example : ¬ IsExAnteStable strictProblem (induced coin) := by
  intro h
  refine not_isStable_swapped (isStable_of_isExAnteStable_induced coin_nonneg h rfl swapped ?_)
  have : swapped ≠ straight := by decide
  simp [coin, this]

-- The matrix of the stable matching is ex ante stable, and a random matching.
example : IsExAnteStable strictProblem (matchingMatrix straight) :=
  (isExAnteStable_matchingMatrix_iff straight).2 isStable_straight

example : IsRandomMatching strictProblem (matchingMatrix straight) :=
  (isRandomMatching_matchingMatrix_iff straight).2 (isMatching_straight _ fun _ => rfl)

-- With equal priorities, the uniform random matching is strongly ex ante stable.
example : IsStronglyExAnteStable tiedProblem (fun _ _ => 1 / 2) := by
  refine ⟨fun i j c ⟨_, hhigh, _⟩ => ?_, fun i j c ⟨_, hlt, _⟩ => lt_irrefl _ hlt⟩
  exact hhigh.2 trivial

-- The matrix of a matching is ex ante stable but not strongly ex ante stable.
example : IsExAnteStable tiedProblem (matchingMatrix straight) ∧
    ¬ IsStronglyExAnteStable tiedProblem (matchingMatrix straight) := by
  refine ⟨fun i j c ⟨_, hhigh, _⟩ => hhigh.2 trivial, fun ⟨_, h⟩ => h 1 0 0 ⟨⟨trivial, trivial⟩,
    ?_, 1, ?_, ?_⟩⟩
  · simp [matchingMatrix, straight]
  · show (0 : Fin 2) < 1
    decide
  · simp [matchingMatrix, straight]

end MathlibExtTest.GameTheory.Matching.SchoolChoiceLotteries
