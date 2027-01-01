/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.PluralityVoteRewards
import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import Mathlib.Tactic

/-!
# Plurality-vote rewards: tests

The votes are independent draws; the convergence examples use `N ≥ 1` and `η > 0`.

* One vote (`N = 1`): every answer is rewarded with its own probability, `w_1(y; x) = x(y)`.
* Two answers and three votes: the favourite with probability `p` wins with probability
  `p³ + 3p²(1 - p)`.
* Two answers and two votes: the answers win with probabilities `p²` and `(1 - p)²`; the two split
  votes have no winner.
* A uniform start stays uniform.
* Three answers with probabilities `2/5`, `2/5` and `1/5`: the limit is `(1/2, 1/2, 0)`.
* For a law, the step is the optimal policy of the reward `η w_N(·; x)` with a relative-entropy
  penalty of weight `1` towards `x`.
* Two answers with probabilities `2/3` and `1/3`, whichever is correct: the first tends to
  probability `1` and the second to `0`.
-/


namespace CSLibExtTest.MachineLearning.VerifiableRewards.PluralityVoteRewardsTests

open Finset Cslib.MachineLearning.VerifiableRewards.PluralityVote

-- Sums over the votes of three voters between two answers.
private theorem sum_votes_three (f : (Fin 3 → Fin 2) → ℝ) :
    ∑ v, f v = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a, b, c] := by
  rw [← (Fin.consEquiv fun _ : Fin 3 ↦ Fin 2).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← (Fin.consEquiv fun _ : Fin 2 ↦ Fin 2).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← (Fin.consEquiv fun _ : Fin 1 ↦ Fin 2).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_unique]
  congr 1

example (p : ℝ) :
    winProb 3 ![p, 1 - p] 0 = p ^ 3 + 3 * p ^ 2 * (1 - p) := by
  rw [winProb, sum_votes_three]
  simp +decide only [Fin.sum_univ_two, Fin.prod_univ_three, ↓reduceIte]
  simp
  ring

-- Sums over the votes of two voters between two answers.
private theorem sum_votes_two (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ v, f v = ∑ a : Fin 2, ∑ b : Fin 2, f ![a, b] := by
  rw [← (Fin.consEquiv fun _ : Fin 2 ↦ Fin 2).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← (Fin.consEquiv fun _ : Fin 1 ↦ Fin 2).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_unique]
  congr 1

/-! ### Two votes: the split votes have no winner -/

example (p : ℝ) : winProb 2 ![p, 1 - p] 0 = p ^ 2 ∧ winProb 2 ![p, 1 - p] 1 = (1 - p) ^ 2 := by
  constructor <;>
  · rw [winProb, sum_votes_two]
    simp +decide only [Fin.sum_univ_two, Fin.prod_univ_two, ↓reduceIte]
    simp
    ring

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ### One vote -/

example (x : Y → ℝ) (y : Y) : winProb 1 x y = x y := by
  have hv : ∀ v : Fin 1 → Y, ∀ a, votes v a = if v 0 = a then 1 else 0 := fun v a ↦ by
    unfold votes Cslib.MachineLearning.Bandit.OffPolicyEvaluation.count
    split_ifs with h
    · rw [Finset.filter_true_of_mem fun i _ ↦ by rw [Fin.fin_one_eq_zero i]; exact h, card_univ,
        Fintype.card_fin]
    · rw [Finset.filter_false_of_mem fun i _ ↦ by rw [Fin.fin_one_eq_zero i]; exact h,
        card_empty]
  have hw : ∀ v : Fin 1 → Y, IsStrictWinner v y ↔ v 0 = y := fun v ↦ by
    constructor
    · intro h
      by_contra hne
      have := h (v 0) hne
      rw [hv, hv] at this
      simp [hne] at this
    · intro h a ha
      rw [hv, hv, h]
      simp [Ne.symm ha]
  unfold winProb
  have e : ∀ v : Fin 1 → Y, (if IsStrictWinner v y then ∏ i, x (v i) else 0) =
      (fun a ↦ if a = y then x a else 0) (Equiv.funUnique (Fin 1) Y v) := fun v ↦ by
    simp only [Equiv.funUnique_apply, Fin.prod_univ_one]
    by_cases h : v 0 = y
    · have h1 : IsStrictWinner v y := (hw v).2 h
      have h2 : v default = y := h
      simp only [h1, h2, ↓reduceIte]
      rw [h]
    · have h1 : ¬ IsStrictWinner v y := fun h' ↦ h ((hw v).1 h')
      have h2 : ¬ v default = y := h
      simp only [h1, h2, ↓reduceIte]
  rw [sum_congr rfl fun v _ ↦ e v]
  exact ((Equiv.funUnique (Fin 1) Y).sum_comp (fun a ↦ if a = y then x a else 0)).trans
    (Fintype.sum_ite_eq' y x)

/-! ### A uniform start stays uniform -/

example [Nonempty Y] {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) (t : ℕ) (a : Y) :
    (pluralityStep N η)^[t] (fun _ ↦ 1 / (Fintype.card Y : ℝ)) a = 1 / (Fintype.card Y : ℝ) := by
  have hc : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have h := tendsto_pluralityStep_iterate hN hη (x₀ := fun _ : Y ↦ 1 / (Fintype.card Y : ℝ))
    (fun _ ↦ by positivity) (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp)
  have heq : ∀ b, (pluralityStep N η)^[t] (fun _ ↦ 1 / (Fintype.card Y : ℝ)) b =
      (pluralityStep N η)^[t] (fun _ ↦ 1 / (Fintype.card Y : ℝ)) a := fun b ↦
    ((h.2.1 t a b).2).2 rfl
  have hsum := (h.1 t).2
  rw [sum_congr rfl fun b _ ↦ heq b, sum_const, card_univ, nsmul_eq_mul] at hsum
  field_simp
  linarith

/-! ### The initial favourite wins, right or wrong -/

example {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) :
    Filter.Tendsto (fun t ↦ (pluralityStep N η)^[t] ![2 / 3, 1 / 3] 0) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun t ↦ (pluralityStep N η)^[t] ![2 / 3, 1 / 3] 1) Filter.atTop
        (nhds 0) := by
  have h := (tendsto_pluralityStep_iterate hN hη (x₀ := ![(2 : ℝ) / 3, 1 / 3])
    (fun a ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)).2.2.2 0
    (fun a ↦ by fin_cases a <;> norm_num)
  have hM : #{z | ![(2 : ℝ) / 3, 1 / 3] z = ![(2 : ℝ) / 3, 1 / 3] 0} = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext z
    fin_cases z <;> norm_num
  refine ⟨?_, h.2 1 (by norm_num)⟩
  have h1 := h.1
  rw [hM] at h1
  simpa using h1

/-! ### Two tied favourites and a third answer -/

example {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) :
    Filter.Tendsto (fun t ↦ (pluralityStep N η)^[t] ![2 / 5, 2 / 5, 1 / 5] 0) Filter.atTop
        (nhds (1 / 2)) ∧
      Filter.Tendsto (fun t ↦ (pluralityStep N η)^[t] ![2 / 5, 2 / 5, 1 / 5] 1) Filter.atTop
        (nhds (1 / 2)) ∧
      Filter.Tendsto (fun t ↦ (pluralityStep N η)^[t] ![2 / 5, 2 / 5, 1 / 5] 2) Filter.atTop
        (nhds 0) := by
  have h := (tendsto_pluralityStep_iterate hN hη (x₀ := ![(2 : ℝ) / 5, 2 / 5, 1 / 5])
    (fun a ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)).2.2.2
  have hmax : ∀ y : Fin 3, y ≠ 2 → ∀ z : Fin 3,
      ![(2 : ℝ) / 5, 2 / 5, 1 / 5] z ≤ ![(2 : ℝ) / 5, 2 / 5, 1 / 5] y := by
    intro y hy z
    fin_cases y <;> fin_cases z <;> first | exact absurd rfl hy | norm_num
  have hM : ∀ y : Fin 3, y ≠ 2 →
      #{z | ![(2 : ℝ) / 5, 2 / 5, 1 / 5] z = ![(2 : ℝ) / 5, 2 / 5, 1 / 5] y} = 2 := by
    intro y hy
    have e : ({z | ![(2 : ℝ) / 5, 2 / 5, 1 / 5] z = ![(2 : ℝ) / 5, 2 / 5, 1 / 5] y} :
        Finset (Fin 3)) = {0, 1} := by
      ext z
      fin_cases y <;> fin_cases z <;> first | exact absurd rfl hy | norm_num
    rw [e]
    rfl
  have h0 := h 0 (hmax 0 (by decide))
  have h1 := h 1 (hmax 1 (by decide))
  rw [hM 0 (by decide)] at h0
  rw [hM 1 (by decide)] at h1
  exact ⟨by simpa using h0.1, by simpa using h1.1, h0.2 2 (by norm_num)⟩

/-! ### The step as a policy with a relative-entropy penalty -/

example (N : ℕ) (η : ℝ) (x : PMF Y) (y : Y) :
    pluralityStep N η (fun a ↦ (x a).toReal) y =
      (Cslib.MachineLearning.KLRegularizedReward.optimalPolicy
        (fun p : Unit × Y ↦ η * winProb N (fun a ↦ (x a).toReal) p.2)
        (fun _ ↦ x) 1 () y).toReal := by
  rw [Cslib.MachineLearning.KLRegularizedReward.optimalPolicy_toReal]
  simp [pluralityStep, Cslib.MachineLearning.KLRegularizedReward.partitionFunction]

end CSLibExtTest.MachineLearning.VerifiableRewards.PluralityVoteRewardsTests
