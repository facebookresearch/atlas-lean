/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.PluralityOneMoreVote
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests: one more vote in a plurality vote with random ties

Every hypothesis of the examples is proved.
-/

open Finset MathlibExt.Probability.Combinatorics.PluralityOneMoreVote

namespace MathlibExtTest.Probability.Combinatorics.PluralityOneMoreVote

/-! ### One answer and the uniform law -/

-- With one possible answer, it wins with probability one after any number of votes.
theorem one_answer (n : ℕ) : winProb (fun _ : Unit ↦ (1 : ℝ)) n () = 1 := by
  have h := most_and_least_likely (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (by simp) ()
  have h1 : winProb (fun _ : Unit ↦ (1 : ℝ)) 0 () ≤ winProb (fun _ : Unit ↦ (1 : ℝ)) n () :=
    (h.1 fun _ ↦ le_rfl) (Nat.zero_le n)
  have h2 : winProb (fun _ : Unit ↦ (1 : ℝ)) n () ≤ winProb (fun _ : Unit ↦ (1 : ℝ)) 0 () :=
    (h.2 fun _ ↦ le_rfl) (Nat.zero_le n)
  have h0 := (first_two_votes (fun _ : Unit ↦ (1 : ℝ)) ()).1
  rw [le_antisymm h2 h1, h0]
  simp

-- Under the uniform law on `K ≥ 1` answers, every answer wins with probability `1/K` after any
-- number of votes, `n = 0` included.
theorem uniform_law (K : ℕ) [NeZero K] (n : ℕ) (y : Fin K) :
    winProb (fun _ : Fin K ↦ (1 / K : ℝ)) n y = 1 / K := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hsum : ∑ _z : Fin K, (1 / K : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h := most_and_least_likely (fun _ : Fin K ↦ (1 / K : ℝ)) (fun _ ↦ by positivity) hsum y
  have h1 : winProb (fun _ : Fin K ↦ (1 / K : ℝ)) 0 y ≤ winProb (fun _ : Fin K ↦ (1 / K : ℝ)) n y :=
    (h.1 fun _ ↦ le_rfl) (Nat.zero_le n)
  have h2 : winProb (fun _ : Fin K ↦ (1 / K : ℝ)) n y ≤ winProb (fun _ : Fin K ↦ (1 / K : ℝ)) 0 y :=
    (h.2 fun _ ↦ le_rfl) (Nat.zero_le n)
  rw [le_antisymm h2 h1, (first_two_votes _ y).1, Fintype.card_fin]

/-! ### The numbers of three-answer laws -/

-- The law `(2/5, 3/10, 3/10)`.
private noncomputable def lawA : Fin 3 → ℝ := ![2 / 5, 3 / 10, 3 / 10]

-- The law has total one.
private lemma sum_lawA : ∑ z, lawA z = 1 := by
  simp only [Fin.sum_univ_three, lawA]
  norm_num

-- The probability that two answers agree.
private lemma sum_sq_lawA : ∑ z, lawA z ^ 2 = 17 / 50 := by
  simp only [Fin.sum_univ_three, lawA]
  norm_num

-- For `(2/5, 3/10, 3/10)` the first answer wins with probability `1/3` without votes, `2/5`
-- after one and two votes, `53/125` after three and `274/625` after four.
theorem numbers_lawA :
    winProb lawA 0 0 = 1 / 3 ∧ winProb lawA 1 0 = 2 / 5 ∧ winProb lawA 2 0 = 2 / 5 ∧
      winProb lawA 3 0 = 53 / 125 ∧ winProb lawA 4 0 = 274 / 625 := by
  obtain ⟨h0, h1, h2⟩ := first_two_votes lawA 0
  obtain ⟨h3, h4, -⟩ := third_and_fourth_votes lawA sum_lawA 0
  have h3' : winProb lawA 3 0 = 53 / 125 := by
    rw [h3, sum_sq_lawA]
    simp only [lawA]
    norm_num
  refine ⟨by rw [h0]; simp, by rw [h1]; simp [lawA], by rw [h2 sum_lawA]; simp [lawA], h3', ?_⟩
  rw [show (univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    Finset.sum_pair (by decide), show ({1, 2} : Finset (Fin 3)).erase 1 = {2} by decide,
    show ({1, 2} : Finset (Fin 3)).erase 2 = {1} by decide, Finset.sum_singleton,
    Finset.sum_singleton, h3'] at h4
  have e0 : lawA 0 = 2 / 5 := rfl
  have e1 : lawA 1 = 3 / 10 := rfl
  have e2 : lawA 2 = 3 / 10 := rfl
  rw [e0, e1, e2] at h4
  linarith

-- With three answers the fourth vote changes the probability that the first answer wins by
-- `2 p₀ p₁ p₂ (3 p₀ - 1)`: it helps when `p₀ > 1/3` and hurts when `p₀ < 1/3`, all positive.
theorem fourth_vote_three_answers (p : Fin 3 → ℝ) (hp : ∑ z, p z = 1) :
    winProb p 4 0 - winProb p 3 0 = 2 * p 0 * p 1 * p 2 * (3 * p 0 - 1) := by
  rw [(third_and_fourth_votes p hp 0).2.1,
    show (univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    Finset.sum_pair (by decide), show ({1, 2} : Finset (Fin 3)).erase 1 = {2} by decide,
    show ({1, 2} : Finset (Fin 3)).erase 2 = {1} by decide, Finset.sum_singleton,
    Finset.sum_singleton]
  rw [Fin.sum_univ_three] at hp
  linear_combination (-(2 * p 0 * p 1 * p 2)) * hp

-- A likely answer that is not the most likely: for `(5/12, 1/3, 1/4)` the second answer wins
-- with probability `1/3` after two votes and `71/216 < 1/3` after three, since
-- `0 < 1/3 < 25/72`, the probability that two answers agree.
theorem third_vote_hurts :
    winProb ![5 / 12, 1 / 3, 1 / 4] 2 1 = 1 / 3 ∧ winProb ![5 / 12, 1 / 3, 1 / 4] 3 1 = 71 / 216 ∧
      winProb ![5 / 12, 1 / 3, 1 / 4] 3 1 < winProb ![5 / 12, 1 / 3, 1 / 4] 2 1 := by
  have hp : ∑ z, (![5 / 12, 1 / 3, 1 / 4] : Fin 3 → ℝ) z = 1 := by
    simp only [Fin.sum_univ_three]
    norm_num
  have hsq : ∑ z, (![5 / 12, 1 / 3, 1 / 4] : Fin 3 → ℝ) z ^ 2 = 25 / 72 := by
    simp only [Fin.sum_univ_three]
    norm_num
  have h2 := (first_two_votes (![5 / 12, 1 / 3, 1 / 4] : Fin 3 → ℝ) 1).2.2 hp
  obtain ⟨h3, -, h3lt⟩ := third_and_fourth_votes (![5 / 12, 1 / 3, 1 / 4] : Fin 3 → ℝ) hp 1
  have hnn : ∀ z, 0 ≤ (![5 / 12, 1 / 3, 1 / 4] : Fin 3 → ℝ) z := by
    intro z; fin_cases z <;> norm_num
  refine ⟨by rw [h2]; norm_num, by rw [h3, hsq]; norm_num, (h3lt hnn).2 ⟨?_, ?_⟩⟩
  · norm_num
  · rw [hsq]; norm_num

-- For `(3/10, 7/25, 7/50, 7/50, 7/50)` the second answer goes from `7/25` after two votes to
-- `4606/15625` after three.
theorem third_vote_helps :
    winProb ![3 / 10, 7 / 25, 7 / 50, 7 / 50, 7 / 50] 2 1 = 7 / 25 ∧
      winProb ![3 / 10, 7 / 25, 7 / 50, 7 / 50, 7 / 50] 3 1 = 4606 / 15625 := by
  have hp : ∑ z, (![3 / 10, 7 / 25, 7 / 50, 7 / 50, 7 / 50] : Fin 5 → ℝ) z = 1 := by
    simp only [Fin.sum_univ_five]
    norm_num
  have hsq : ∑ z, (![3 / 10, 7 / 25, 7 / 50, 7 / 50, 7 / 50] : Fin 5 → ℝ) z ^ 2 = 142 / 625 := by
    simp only [Fin.sum_univ_five]
    norm_num
  have h2 := (first_two_votes (![3 / 10, 7 / 25, 7 / 50, 7 / 50, 7 / 50] : Fin 5 → ℝ) 1).2.2 hp
  have h3 := (third_and_fourth_votes
    (![3 / 10, 7 / 25, 7 / 50, 7 / 50, 7 / 50] : Fin 5 → ℝ) hp 1).1
  exact ⟨by rw [h2]; norm_num, by rw [h3, hsq]; norm_num⟩

/-! ### Two answers -/

-- Two answers, right with probability `2/3`: the right answer wins with probability `20/27`
-- after three votes and after four.
theorem two_answers_even_vote :
    winProb (fun b : Bool ↦ if b then (2 / 3 : ℝ) else 1 / 3) 3 true = 20 / 27 ∧
      winProb (fun b : Bool ↦ if b then (2 / 3 : ℝ) else 1 / 3) 4 true = 20 / 27 := by
  have hp : ∑ b, (fun b : Bool ↦ if b then (2 / 3 : ℝ) else 1 / 3) b = 1 := by
    simp only [Fintype.sum_bool]
    norm_num
  have h3 := (third_and_fourth_votes _ hp true).1
  have h4 := even_votes_two_answers rfl _ hp 1 true
  have hsq : ∑ b, (fun b : Bool ↦ if b then (2 / 3 : ℝ) else 1 / 3) b ^ 2 = 5 / 9 := by
    simp only [Fintype.sum_bool]
    norm_num
  have h3' : winProb (fun b : Bool ↦ if b then (2 / 3 : ℝ) else 1 / 3) 3 true = 20 / 27 := by
    rw [h3, hsq]
    norm_num
  exact ⟨h3', by rw [h4]; exact h3'⟩

/-! ### The identity for one more vote -/

-- One vote after none, for three answers: the identity gives `p(y) - 1/3`.
theorem first_vote_gain (p : Fin 3 → ℝ) (hp : ∑ z, p z = 1) :
    winProb p 1 0 - winProb p 0 0 = p 0 - 1 / 3 := by
  rw [gain_of_one_more_vote p hp 0 0, MathlibExt.Probability.FiniteProbability.expectation,
    Fintype.sum_unique]
  have hL : ∀ v : Fin 0 → Fin 3, leaders v = univ := by
    intro v
    ext a
    simp [leaders]
  rw [hL, Finset.card_univ, Fintype.card_fin, hp]
  simp

end MathlibExtTest.Probability.Combinatorics.PluralityOneMoreVote
