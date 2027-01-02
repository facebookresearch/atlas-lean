/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.BestNumberOfVotes

/-!
# Tests: the best number of accepting checks

* `no_check`: with no check, gain 2 and cost 1, every answer is accepted, with value 1.
* `one_check`: with one check and equal gain and cost, an answer is accepted when the check
  accepts, with value T − F.
* `nine_checks`: for T = 9/10, F = 1/5 and nine checks, 6 accepting checks are best, with exact
  values for 6 and for the majority of 5, and 5/9 < s ≤ 2/3.
* `fair_verifier`: for T = 3/4 and F = 1/4, s = 1/2, and two checks give a tie between 1 and 2
  accepting checks.
* `accept_all_or_none`: a high gain makes accepting every answer best, a high cost accepting
  none.
* `random_rule`: on one check, the rule that accepts with probability 1/2 an answer whose check
  rejects is worse than the best rule.
* `indulgent_verifier`: for T = 9/10 and F = 1/5 the best number of votes exceeds the strict
  majority for all large m.
* `most_powerful`: among the rules that accept a wrong answer at most as often as the best rule,
  none accepts a right answer more often.
-/

open Finset Filter ProbabilityTheory MathlibExt.Probability.Statistics.BestNumberOfVotes

namespace MathlibExtTest.Probability.Statistics.BestNumberOfVotes

-- The best number of votes from two neighbouring values: if one more vote helps after `k`
-- votes and not after `k + 1`, the best number is `k + 1`.
theorem best_of_values {m k : ℕ} {T F α β : ℝ} (hF : 0 < F) (hFT : F < T) (hT : T < 1)
    (hα : 0 < α) (hβ : 0 < β) (hk : k + 1 ≤ m)
    (h1 : votesValue m T F α β k < votesValue m T F α β (k + 1))
    (h2 : votesValue m T F α β (k + 2) ≤ votesValue m T F α β (k + 1)) :
    bestVotes m T F α β = k + 1 := by
  have b := (best_number_of_votes (m := m) hF hFT hT hα hβ).1
  have e1 := (b k (by omega)).1 h1
  have e2 : ¬ ((k + 1 : ℕ) : ℝ) < m * voteShare T F + voteOffset T F α β :=
    fun h => absurd h2 (not_le.2 ((b (k + 1) hk).2 h))
  have hc : ⌈(m : ℝ) * voteShare T F + voteOffset T F α β⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast at e2 ⊢
    exact ⟨by simpa using e1, not_lt.1 e2⟩
  rw [bestVotes, hc]
  omega

-- With equal gain and cost the offset is zero.
theorem offset_equal (T F a : ℝ) : voteOffset T F a a = 0 := by
  rcases eq_or_ne a 0 with h | h
  · simp [voteOffset, h]
  · simp [voteOffset, div_self h]

/-- **With no check, every answer is accepted when the gain exceeds the cost.** For
0 < F < T < 1, no check (m = 0), gain α = 2 and cost β = 1, the best rule accepts every
answer and its value is α − β = 1. -/
theorem no_check {T F : ℝ} (hF : 0 < F) (hFT : F < T) (hT : T < 1) :
    bestVotes 0 T F 2 1 = 0 ∧ votesValue 0 T F 2 1 0 = 1 := by
  have v := value_of_votes 0 T F 2 1
  have b := (best_number_of_votes (m := 0) hF hFT hT two_pos one_pos).1
  have h0 : ¬ ((0 : ℕ) : ℝ) < (0 : ℕ) * voteShare T F + voteOffset T F 2 1 := by
    rw [← b 0 le_rfl, v.2.1, v.2.2.1]
    norm_num
  refine ⟨?_, by rw [v.2.1]; norm_num⟩
  rw [bestVotes, Nat.ceil_eq_zero.2 (by push_cast at h0 ⊢; linarith)]
  rfl

/-- **With one check and equal gain and cost, the answer is accepted when the check
accepts.** For 0 < F < T < 1 and α = β = 1, the best number of accepting checks out of one is
1, with value T − F. -/
theorem one_check {T F : ℝ} (hF : 0 < F) (hFT : F < T) (hT : T < 1) :
    bestVotes 1 T F 1 1 = 1 ∧ votesValue 1 T F 1 1 1 = T - F := by
  have v := value_of_votes 1 T F 1 1
  have h11 : votesValue 1 T F 1 1 1 = T - F := by
    have := v.2.2.2 (k := 0) (by norm_num)
    rw [v.2.1] at this
    norm_num at this
    linarith
  refine ⟨best_of_values (k := 0) hF hFT hT one_pos one_pos le_rfl ?_ ?_, h11⟩
  · rw [v.2.1, h11]
    linarith
  · rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, v.2.2.1, h11]
    linarith

/-- **For nine checks of a verifier with T = 9/10 and F = 1/5, six accepting checks are
better than a majority of five.** With α = β = 1 and m = 9, the best number of accepting
checks is 6, with value 494301269/500000000 ≈ 0.98860, while 5 accepting checks give
24488191/25000000 ≈ 0.97953; the share s lies between 5/9 and 2/3. -/
theorem nine_checks :
    bestVotes 9 (9 / 10) (1 / 5) 1 1 = 6 ∧
    votesValue 9 (9 / 10) (1 / 5) 1 1 6 = 494301269 / 500000000 ∧
    votesValue 9 (9 / 10) (1 / 5) 1 1 5 = 24488191 / 25000000 ∧
    5 / 9 < voteShare (9 / 10) (1 / 5) ∧ voteShare (9 / 10) (1 / 5) ≤ 2 / 3 := by
  have h5 : votesValue 9 (9 / 10) (1 / 5) 1 1 5 = 24488191 / 25000000 := by
    rw [votesValue, binomTail, binomTail, show Icc 5 9 = {5, 6, 7, 8, 9} by rfl]
    simp [Nat.choose]
    norm_num
  have h6 : votesValue 9 (9 / 10) (1 / 5) 1 1 6 = 494301269 / 500000000 := by
    rw [votesValue, binomTail, binomTail, show Icc 6 9 = {6, 7, 8, 9} by rfl]
    simp [Nat.choose]
    norm_num
  have h7 : votesValue 9 (9 / 10) (1 / 5) 1 1 7 = 473357003 / 500000000 := by
    rw [votesValue, binomTail, binomTail, show Icc 7 9 = {7, 8, 9} by rfl]
    simp [Nat.choose]
    norm_num
  have hF : (0 : ℝ) < 1 / 5 := by norm_num
  have hFT : (1 / 5 : ℝ) < 9 / 10 := by norm_num
  have hT : (9 / 10 : ℝ) < 1 := by norm_num
  have b := (best_number_of_votes (m := 9) hF hFT hT one_pos one_pos).1
  have e1 := (b 5 (by norm_num)).1 (by rw [h5, h6]; norm_num)
  have e2 : ¬ ((6 : ℕ) : ℝ) < (9 : ℕ) * voteShare (9 / 10) (1 / 5) + voteOffset (9 / 10)
      (1 / 5) 1 1 := fun h => by
    have := (b 6 (by norm_num)).2 h
    rw [h6, h7] at this
    norm_num at this
  rw [offset_equal] at e1 e2
  push_cast at e1 e2
  have hK : bestVotes 9 (9 / 10) (1 / 5) 1 1 = 6 :=
    best_of_values (k := 5) hF hFT hT one_pos one_pos (by norm_num)
      (by rw [h5, h6]; norm_num) (by rw [h6, h7]; norm_num)
  exact ⟨hK, h6, h5, by linarith, by linarith⟩

/-- **A verifier with T + F = 1 makes the majority the best share, and can give a tie.** For
T = 3/4 and F = 1/4 the share is s = 1/2. With α = β = 1 and m = 2 the best number of
accepting checks is 1 = ms + c, and 2 accepting checks have the same value 1/2. -/
theorem fair_verifier :
    voteShare (3 / 4) (1 / 4) = 1 / 2 ∧ bestVotes 2 (3 / 4) (1 / 4) 1 1 = 1 ∧
    votesValue 2 (3 / 4) (1 / 4) 1 1 1 = 1 / 2 ∧ votesValue 2 (3 / 4) (1 / 4) 1 1 2 = 1 / 2 := by
  have hF : (0 : ℝ) < 1 / 4 := by norm_num
  have hFT : (1 / 4 : ℝ) < 3 / 4 := by norm_num
  have hT : (3 / 4 : ℝ) < 1 := by norm_num
  have h0 : votesValue 2 (3 / 4) (1 / 4) 1 1 0 = 0 := by
    rw [(value_of_votes 2 _ _ 1 1).2.1]
    norm_num
  have h1 : votesValue 2 (3 / 4) (1 / 4) 1 1 1 = 1 / 2 := by
    rw [votesValue, binomTail, binomTail, show Icc 1 2 = {1, 2} by rfl]
    simp [Nat.choose]
    norm_num
  have h2 : votesValue 2 (3 / 4) (1 / 4) 1 1 2 = 1 / 2 := by
    rw [votesValue, binomTail, binomTail, show Icc 2 2 = {2} by rfl]
    simp [Nat.choose]
    norm_num
  refine ⟨(vote_share_between hF hFT hT).2.2.1.2 (by norm_num),
    best_of_values (k := 0) hF hFT hT one_pos one_pos (by norm_num) (by rw [h0, h1]; norm_num)
      (by rw [show (0 + 2 : ℕ) = 2 from rfl, h1, h2]), h1, h2⟩

/-- **A high gain makes accepting every answer best, a high cost accepting none.** For one
check of a verifier with T = 9/10 and F = 1/5: with gain α = 10 and cost β = 1 the best rule
accepts every answer, and with α = 1 and β = 5 it accepts none. -/
theorem accept_all_or_none :
    bestVotes 1 (9 / 10) (1 / 5) 10 1 = 0 ∧ bestVotes 1 (9 / 10) (1 / 5) 1 5 = 2 := by
  have hF : (0 : ℝ) < 1 / 5 := by norm_num
  have hFT : (1 / 5 : ℝ) < 9 / 10 := by norm_num
  have hT : (9 / 10 : ℝ) < 1 := by norm_num
  have v1 := value_of_votes 1 (9 / 10) (1 / 5) 10 1
  have v2 := value_of_votes 1 (9 / 10) (1 / 5) 1 5
  have d1 := v1.2.2.2 (k := 0) (by norm_num)
  have d2 := v2.2.2.2 (k := 0) (by norm_num)
  rw [v1.2.1] at d1
  rw [v2.2.1] at d2
  norm_num at d1 d2
  constructor
  · have b := (best_number_of_votes (m := 1) hF hFT hT (by norm_num : (0 : ℝ) < 10)
      one_pos).1 0 (by norm_num)
    have h0 : ¬ ((0 : ℕ) : ℝ) < (1 : ℕ) * voteShare (9 / 10) (1 / 5) +
        voteOffset (9 / 10) (1 / 5) 10 1 := by
      rw [← b, v1.2.1]
      linarith
    rw [bestVotes, Nat.ceil_eq_zero.2 (by push_cast at h0 ⊢; linarith)]
    rfl
  · have b := (best_number_of_votes (m := 1) hF hFT hT one_pos
      (by norm_num : (0 : ℝ) < 5)).1 1 le_rfl
    have h1 := b.1 (by rw [v2.2.2.1]; linarith)
    have hc : 1 < ⌈(1 : ℕ) * voteShare (9 / 10) (1 / 5) + voteOffset (9 / 10) (1 / 5) 1 5⌉₊ :=
      Nat.lt_ceil.2 (by exact_mod_cast h1)
    rw [bestVotes]
    omega

/-- **A rule that sometimes accepts a rejected answer is worse.** For one check of a verifier
with T = 9/10 and F = 1/5 and α = β = 1, the rule that accepts an answer whose check accepts
and accepts with probability 1/2 an answer whose check rejects has the value 7/20, below the
value 7/10 of the best rule. -/
theorem random_rule :
    1 * ∑ x : Finset (Fin 1), (if x = ∅ then (1 / 2 : ℝ) else 1) *
        ((9 / 10 : ℝ) ^ #x * (1 - 9 / 10) ^ (1 - #x)) -
      1 * ∑ x : Finset (Fin 1), (if x = ∅ then (1 / 2 : ℝ) else 1) *
        ((1 / 5 : ℝ) ^ #x * (1 - 1 / 5) ^ (1 - #x)) = 7 / 20 ∧
    7 / 20 ≤ votesValue 1 (9 / 10) (1 / 5) 1 1 (bestVotes 1 (9 / 10) (1 / 5) 1 1) ∧
    votesValue 1 (9 / 10) (1 / 5) 1 1 (bestVotes 1 (9 / 10) (1 / 5) 1 1) = 7 / 10 := by
  have hF : (0 : ℝ) < 1 / 5 := by norm_num
  have hFT : (1 / 5 : ℝ) < 9 / 10 := by norm_num
  have hT : (9 / 10 : ℝ) < 1 := by norm_num
  have huniv : (univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hval : 1 * ∑ x : Finset (Fin 1), (if x = ∅ then (1 / 2 : ℝ) else 1) *
        ((9 / 10 : ℝ) ^ #x * (1 - 9 / 10) ^ (1 - #x)) -
      1 * ∑ x : Finset (Fin 1), (if x = ∅ then (1 / 2 : ℝ) else 1) *
        ((1 / 5 : ℝ) ^ #x * (1 - 1 / 5) ^ (1 - #x)) = 7 / 20 := by
    rw [huniv]
    simp
    norm_num
  have b := (best_number_of_votes (m := 1) hF hFT hT one_pos one_pos).2.2.2.2
    (fun x => if x = ∅ then 1 / 2 else 1) (fun x => by split_ifs <;> norm_num)
    (fun x => by split_ifs <;> norm_num)
  obtain ⟨hK, hK1⟩ := one_check hF hFT hT
  refine ⟨hval, hval ▸ b, ?_⟩
  rw [hK, hK1]
  norm_num

/-- **For an indulgent verifier the best number of votes exceeds the majority for all large numbers
of checks.** For T = 9/10 and F = 1/5, so T + F > 1, and α = β = 1, the best number of accepting
checks out of m is larger than the strict majority ⌊m/2⌋ + 1 for all large m. -/
theorem indulgent_verifier :
    ∀ᶠ m : ℕ in atTop, m / 2 + 1 < bestVotes m (9 / 10) (1 / 5) 1 1 :=
  (((vote_share_between (by norm_num) (by norm_num) (by norm_num)).2.2.2.2 one_pos
    one_pos).2.1 (by norm_num))

/-- **The best rule also accepts the most right answers among the rules that accept wrong ones
no more often.** Let m be a natural number, 0 < F < T < 1 and α, β > 0, and let K be the best
number of accepting checks out of m. Let φ give to each set x of accepting checks a probability
φ(x) ∈ [0, 1] of accepting the answer. If φ accepts a wrong answer with probability at most
the probability F_K that at least K of m checks accept it, then φ accepts a right answer with
probability at most the probability T_K that at least K of m checks accept it. -/
theorem most_powerful {m : ℕ} {T F α β : ℝ} (hF : 0 < F) (hFT : F < T) (hT : T < 1)
    (hα : 0 < α) (hβ : 0 < β) (φ : Finset (Fin m) → ℝ) (h0 : ∀ x, 0 ≤ φ x)
    (h1 : ∀ x, φ x ≤ 1)
    (hsize : ∑ x, φ x * (F ^ #x * (1 - F) ^ (m - #x)) ≤ binomTail m (bestVotes m T F α β) F) :
    ∑ x, φ x * (T ^ #x * (1 - T) ^ (m - #x)) ≤ binomTail m (bestVotes m T F α β) T := by
  have b := (best_number_of_votes (m := m) hF hFT hT hα hβ).2.2.2.2 φ h0 h1
  rw [votesValue] at b
  have : α * ∑ x, φ x * (T ^ #x * (1 - T) ^ (m - #x)) ≤
      α * binomTail m (bestVotes m T F α β) T := by nlinarith
  exact le_of_mul_le_mul_left this hα

end MathlibExtTest.Probability.Statistics.BestNumberOfVotes
