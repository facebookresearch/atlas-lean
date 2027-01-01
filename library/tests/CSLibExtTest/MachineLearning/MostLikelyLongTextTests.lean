/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MostLikelyLongText
import Mathlib.Tactic.IntervalCases

/-!
# Tests for texts that go round a loop

* `one_token`: with one token and weights `1` every text has weight `1`, the best rate is `1` and
  the upper bound of the first theorem is an equality.
* `two_tokens_rate`: with two tokens and the next-token probabilities `(1/2, 1/2)` after the first
  and `(9/10, 1/10)` after the second, the best rate is `√(9/20)`, given by the cycle of two steps,
  whose product `9/20` beats the squares `1/4` and `1/100` of the two cycles of one step.
* `two_tokens_texts`: the text that alternates, from the second token, has probability `81/400`
  for a length of `3 + 1` tokens, below the bound `9/20` of the first theorem.
* `two_tokens_round`: both parts of the second theorem for this chain.
* `scaled_rate`, `scaled_round`: the same chain with doubled weights, which are not probabilities:
  the best rate doubles, and the second theorem holds with the bound `2` on the weights.
* `zero_rate`: when every next-token weight is `0`, the best rate is `0`, the texts of at least
  three tokens have weight `0`, and the root of the greatest weight tends to `0`.
* `large_weights`: one token with weight `2` after itself and first weight `3`, which are not
  probabilities: the root of the greatest weight tends to `2`.
* `negative_first_weight`: the lower bound with a negative first weight.
* `example_two`, `example_half`, `example_three`: the third theorem with two and three tokens.
-/

open Finset Filter Topology Cslib.MachineLearning.MostLikelyLongText
open MathlibExt.Combinatorics.Words.PatternOccurrenceMoments (markovProb)
open ProbabilityTheory (stickyKernel)

namespace CSLibExtTest.MachineLearning.MostLikelyLongText

-- One token gives a cycle of one step.
theorem isCycle_const {S : Type*} (a : S) : IsCycle (fun _ => a) 1 :=
  ⟨one_pos, fun _ => rfl, fun i hi j hj _ => by omega⟩

theorem one_token :
    IsBestCycleRate (fun _ _ : Unit => (1 : ℝ)) 1 ∧
      ∀ T (x : Fin (T + 1) → Unit), markovProb (fun _ => 1) (fun _ _ => 1) x = 1 ∧
        markovProb (fun _ => (1 : ℝ)) (fun _ _ => 1) x ≤
          1 * 1 ^ min T (Fintype.card Unit - 1) * 1 ^ (T + 1 - Fintype.card Unit) := by
  have hρ : IsBestCycleRate (fun _ _ : Unit => (1 : ℝ)) 1 :=
    ⟨zero_le_one, fun c L _ => by simp [cycleProd], fun _ => (), 1, isCycle_const (),
      by simp [cycleProd]⟩
  refine ⟨hρ, fun T x => ⟨by simp [markovProb], ?_⟩⟩
  exact ((max_text_prob_rate fun _ _ => zero_le_one).2 hρ).2.1 zero_le_one (fun _ => le_rfl)
    (fun _ _ => le_rfl) T x

-- The next-token probabilities of the chain with two tokens.
noncomputable def P₂ : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![9 / 10, 1 / 10]]

theorem P₂_nonneg (i j : Fin 2) : 0 ≤ P₂ i j := by
  fin_cases i <;> fin_cases j <;> norm_num [P₂]

theorem P₂_le_one (i j : Fin 2) : P₂ i j ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [P₂]

-- A cycle on two tokens has one or two steps.
theorem cycle_le_two {c : ℕ → Fin 2} {L : ℕ} (hc : IsCycle c L) : L ≤ 2 := by
  classical
  have := Finset.card_le_card_of_injOn (s := range L) (t := (univ : Finset (Fin 2))) c
    (fun _ _ => mem_univ _) (fun i hi j hj hij => hc.2.2 i (mem_range.1 hi) j (mem_range.1 hj) hij)
  simpa using this

-- The best rate of the chain with two tokens, for a number whose square is `9/20`.
theorem two_tokens_rate_of {ρ : ℝ} (hs : ρ ^ 2 = 9 / 20) (hs0 : 0 ≤ ρ) (hhalf : 1 / 2 ≤ ρ) :
    IsBestCycleRate P₂ ρ := by
  refine ⟨hs0, fun c L hc => ?_, fun k => if k % 2 = 0 then 0 else 1, 2,
    ⟨by norm_num, fun k => by simp [Nat.add_mod_right], fun i hi j hj h => ?_⟩, ?_⟩
  · have h1 := hc.1
    have h2 := cycle_le_two hc
    interval_cases L
    · -- one step: a token followed by itself
      have hper : c 1 = c 0 := hc.2.1 0
      simp only [cycleProd, range_one, prod_singleton, zero_add, hper, pow_one]
      rcases Fin.exists_fin_two.1 ⟨c 0, rfl⟩ with h | h <;> rw [h] <;> norm_num [P₂] <;>
        linarith
    · -- two steps: the two tokens one after the other
      have hper : c 2 = c 0 := hc.2.1 0
      have hne : c 0 ≠ c 1 := fun h => by have := hc.2.2 0 (by norm_num) 1 (by norm_num) h; omega
      simp only [cycleProd, prod_range_succ, range_zero, prod_empty, one_mul, zero_add, hper, hs]
      rcases Fin.exists_fin_two.1 ⟨c 0, rfl⟩ with h | h <;>
        rcases Fin.exists_fin_two.1 ⟨c 1, rfl⟩ with h' | h' <;> rw [h, h'] at * <;>
        norm_num [P₂] at hne ⊢
  · interval_cases i <;> interval_cases j <;> simp_all
  · simp only [cycleProd, prod_range_succ, range_zero, prod_empty, one_mul, hs]
    norm_num [P₂]

theorem two_tokens_rate : IsBestCycleRate P₂ (√(9 / 20)) := by
  refine two_tokens_rate_of (Real.sq_sqrt (by norm_num)) (Real.sqrt_nonneg _) ?_
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

theorem two_tokens_texts :
    markovProb (fun _ => 1 / 2) P₂ ![1, 0, 1, 0] = 81 / 400 ∧
      markovProb (fun _ => (1 : ℝ) / 2) P₂ ![1, 0, 1, 0] ≤ 9 / 20 := by
  have hval : markovProb (fun _ => (1 : ℝ) / 2) P₂ ![1, 0, 1, 0] = 81 / 400 := by
    simp [markovProb, Fin.prod_univ_succ, P₂]
    norm_num
  refine ⟨hval, ?_⟩
  have := ((max_text_prob_rate P₂_nonneg).2 two_tokens_rate (p₀ := fun _ => 1 / 2)).2.1
    zero_le_one (fun _ => by norm_num) P₂_le_one 3 ![1, 0, 1, 0]
  rwa [Fintype.card_fin, show 3 + 1 - 2 = 2 by rfl, Real.sq_sqrt (by norm_num), one_pow, one_mul,
    one_mul] at this

theorem two_tokens_round :
    ∃ c L, IsCycle c L ∧ cycleProd P₂ c L = √(9 / 20) ^ L ∧ ∃ r, ∀ T,
      1 / 2 * √(9 / 20) ^ T ≤ markovProb (fun _ => 1 / 2) P₂ (fun t : Fin (T + 1) => c (r + t)) ∧
      ∀ x : Fin (T + 1) → Fin 2, 1 / 2 * √(9 / 20) * markovProb (fun _ => 1 / 2) P₂ x ≤
        markovProb (fun _ => 1 / 2) P₂ (fun t : Fin (T + 1) => c (r + t)) := by
  obtain ⟨c, L, hc, hcL, r, hr⟩ := round_best_cycle P₂_nonneg two_tokens_rate
  refine ⟨c, L, hc, hcL, r, fun T => ?_⟩
  obtain ⟨h1, h2⟩ := hr (p₀ := fun _ => 1 / 2) (by norm_num) T
  refine ⟨h1, fun x => ?_⟩
  have := h2 (A := 1) (B := 1) (fun _ => by norm_num) P₂_le_one x
  simpa using this

theorem scaled_rate : IsBestCycleRate (fun i j => 2 * P₂ i j) (2 * √(9 / 20)) := by
  have h : ∀ c L, cycleProd (fun i j => 2 * P₂ i j) c L = 2 ^ L * cycleProd P₂ c L :=
    fun c L => by simp [cycleProd, prod_mul_distrib]
  obtain ⟨-, hle, c, L, hc, hcL⟩ := two_tokens_rate
  refine ⟨by positivity, fun c L hc => ?_, c, L, hc, ?_⟩
  · rw [h, mul_pow]
    exact mul_le_mul_of_nonneg_left (hle c L hc) (by positivity)
  · rw [h, mul_pow, hcL]

theorem scaled_round :
    ∃ c L, IsCycle c L ∧ ∃ r, ∀ T (x : Fin (T + 1) → Fin 2),
      1 / 2 * (2 * √(9 / 20)) * markovProb (fun _ => 1 / 2) (fun i j => 2 * P₂ i j) x ≤
        1 / 2 * 2 * markovProb (fun _ => 1 / 2) (fun i j => 2 * P₂ i j)
          (fun t : Fin (T + 1) => c (r + t)) := by
  obtain ⟨c, L, hc, -, r, hr⟩ :=
    round_best_cycle (fun i j => mul_nonneg zero_le_two (P₂_nonneg i j)) scaled_rate
  refine ⟨c, L, hc, r, fun T x => ?_⟩
  have := (hr (p₀ := fun _ => 1 / 2) (by norm_num) T).2 (A := 1 / 2) (B := 2) (fun _ => le_rfl)
    (fun i j => by linarith [P₂_le_one i j]) x
  simpa using this

theorem zero_rate :
    IsBestCycleRate (fun _ _ : Fin 2 => (0 : ℝ)) 0 ∧
      (∀ T (x : Fin (T + 3) → Fin 2), markovProb (fun _ => (1 : ℝ) / 2) (fun _ _ => 0) x = 0) ∧
      Tendsto (fun T : ℕ => maxTextProb (fun _ : Fin 2 => (1 : ℝ) / 2) (fun _ _ => 0) T ^
        ((T : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  have hρ : IsBestCycleRate (fun _ _ : Fin 2 => (0 : ℝ)) 0 := by
    refine ⟨le_rfl, fun c L hc => ?_, fun _ => 0, 1, isCycle_const 0, by simp [cycleProd]⟩
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by have := hc.1; omega⟩
    simp [cycleProd]
  obtain ⟨-, h⟩ := max_text_prob_rate (S := Fin 2) (P := fun _ _ => 0) (fun _ _ => le_rfl)
  obtain ⟨-, hup, hlim⟩ := h hρ (p₀ := fun _ => 1 / 2)
  refine ⟨hρ, fun T x => le_antisymm ?_ ?_, hlim fun _ => by norm_num⟩
  · have := hup zero_le_one (B := 1) (fun _ => by norm_num) (fun _ _ => zero_le_one) (T + 2) x
    rwa [Fintype.card_fin, show T + 2 + 1 - 2 = T + 1 by omega, zero_pow (by omega),
      mul_zero] at this
  · simp only [markovProb]
    exact mul_nonneg (by norm_num) (prod_nonneg fun _ _ => le_rfl)

theorem large_weights :
    IsBestCycleRate (fun _ _ : Unit => (2 : ℝ)) 2 ∧
      Tendsto (fun T : ℕ => maxTextProb (fun _ : Unit => (3 : ℝ)) (fun _ _ => 2) T ^
        ((T : ℝ) + 1)⁻¹) atTop (𝓝 2) := by
  have hρ : IsBestCycleRate (fun _ _ : Unit => (2 : ℝ)) 2 :=
    ⟨by norm_num, fun c L _ => by simp [cycleProd], fun _ => (), 1, isCycle_const (),
      by simp [cycleProd]⟩
  exact ⟨hρ, ((max_text_prob_rate fun _ _ => by norm_num).2 hρ).2.2 fun _ => by norm_num⟩

theorem negative_first_weight (T : ℕ) :
    ∃ x : Fin (T + 1) → Fin 2,
      -1 * √(9 / 20) ^ T ≤ markovProb (![-1, 1 / 2] : Fin 2 → ℝ) P₂ x := by
  obtain ⟨x, hx⟩ := ((max_text_prob_rate P₂_nonneg).2 two_tokens_rate
    (p₀ := (![-1, 1 / 2] : Fin 2 → ℝ))).1 T
  refine ⟨x, le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hx⟩
  refine le_inf' _ _ fun i _ => ?_
  fin_cases i <;> norm_num

theorem example_two :
    markovProb (fun _ => 1 / 2) (stickyKernel (fun _ => 1 / 2) (1 / 3))
        (fun _ : Fin 3 => (0 : Fin 2)) = 2 / 9 ∧
      markovProb (fun _ => (1 : ℝ) / 2) (stickyKernel (fun _ => 1 / 2) (1 / 3))
        (![0, 1, 0] : Fin 3 → Fin 2) < 2 / 9 ∧
      ∑ a : Fin 2, markovProb (fun _ => 1 / 2) (stickyKernel (fun _ => 1 / 2) (1 / 3))
        (fun _ : Fin 3 => a) = 4 / 9 := by
  obtain ⟨-, h, -⟩ := constant_texts (K := 2) le_rfl (c := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨hx, -, hsum⟩ := h 2
  have hq : (1 : ℝ) / 3 + (1 - 1 / 3) / (2 : ℕ) = 2 / 3 := by norm_num
  rw [hq] at hx hsum
  simp only [Nat.cast_ofNat] at hx hsum
  refine ⟨?_, ?_, ?_⟩
  · rw [((hx fun _ => 0).2).2 fun _ => rfl]
    norm_num
  · obtain ⟨hle, heq⟩ := hx ![0, 1, 0]
    refine lt_of_lt_of_eq (lt_of_le_of_ne hle fun h => ?_) (by norm_num)
    have := heq.1 h 1
    simp at this
  · rw [hsum]
    norm_num

theorem example_half :
    markovProb (fun _ => 1 / 2) (stickyKernel (fun _ => 1 / 2) (1 / 2))
        (fun _ : Fin 2 => (1 : Fin 2)) = 3 / 8 ∧
      ∑ a : Fin 2, markovProb (fun _ => 1 / 2) (stickyKernel (fun _ => 1 / 2) (1 / 2))
        (fun _ : Fin 2 => a) = 3 / 4 := by
  obtain ⟨-, h, -⟩ := constant_texts (K := 2) le_rfl (c := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hx, -, hsum⟩ := h 1
  have hq : (1 : ℝ) / 2 + (1 - 1 / 2) / (2 : ℕ) = 3 / 4 := by norm_num
  rw [hq] at hx hsum
  simp only [Nat.cast_ofNat] at hx hsum
  refine ⟨?_, ?_⟩
  · rw [((hx fun _ => 1).2).2 fun _ => rfl]
    norm_num
  · rw [hsum]
    norm_num

theorem example_three (T : ℕ) :
    ∑ x : Fin (T + 1) → Fin 3,
        markovProb (fun _ => 1 / 3) (stickyKernel (fun _ => 1 / 3) (1 / 4)) x = 1 ∧
      ∑ a : Fin 3, markovProb (fun _ => 1 / 3) (stickyKernel (fun _ => 1 / 3) (1 / 4))
        (fun _ : Fin (T + 1) => a) = (1 / 2) ^ T ∧
      Tendsto (fun T : ℕ => (1 / 2 : ℝ) ^ T) atTop (𝓝 0) := by
  obtain ⟨-, h, hlim⟩ := constant_texts (K := 3) (by norm_num) (c := 1 / 4) (by norm_num)
    (by norm_num)
  obtain ⟨-, hone, hsum⟩ := h T
  have hq : (1 : ℝ) / 4 + (1 - 1 / 4) / (3 : ℕ) = 1 / 2 := by norm_num
  rw [hq] at hsum hlim
  simp only [Nat.cast_ofNat] at hone hsum
  exact ⟨hone, hsum, hlim⟩

end CSLibExtTest.MachineLearning.MostLikelyLongText
