/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.FewSwitchesHedge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for exponential weights with few changes of expert

* Two experts with the losses `(1, 0)` in each of three rounds and `η = log 2`: the laws of
  exponential weights are `(1/2, 1/2)`, `(1/3, 2/3)` and `(1/5, 4/5)`; the learner changes its
  expert with probabilities `1/6` and `2/15`, `3/10` in total, and loses `31/30` on average;
  independent draws differ with probabilities `1/2` and `2/5`.
* One expert: the learner never changes it.
* Losses `0` for all experts: the learner never changes its expert.
* At least one expert and one round: no change, and the expected loss is the average of the losses.
* The price `c = 0`: the Hoeffding bound of exponential weights.
-/

namespace CSLibExtTest.MachineLearning.FewSwitchesHedge

open Cslib.MachineLearning.FewSwitchesHedge Cslib.MachineLearning.Hedge Finset Real

/-- The losses `1` for the first expert and `0` for the second. -/
noncomputable def oneZero : Fin 2 → ℝ := ![1, 0]

/-- Three rounds with the losses `(1, 0)`. -/
noncomputable def threeRounds : List (Fin 2 → ℝ) := [oneZero, oneZero, oneZero]

/-- **For two experts, the losses $(1, 0)$ in each of three rounds and $\eta = \log 2$, exponential
weights put the mass $1 / (1 + 2^t)$ on the first expert in round $t \le 3$, and
$2^t / (1 + 2^t)$ on the second.** -/
theorem hedgeLaw_threeRounds {t : ℕ} (ht : t ≤ 3) :
    hedgeLaw (log 2) threeRounds t 0 = 1 / (1 + 2 ^ t) ∧
      hedgeLaw (log 2) threeRounds t 1 = 2 ^ t / (1 + 2 ^ t) := by
  have he : exp (-log 2) = 2⁻¹ := by rw [exp_neg, exp_log (by norm_num)]
  interval_cases t <;>
    simp [hedgeLaw, threeRounds, weights, update, total, Fin.sum_univ_two, oneZero, he] <;>
    norm_num

/-- **For two experts, the losses $(1, 0)$ in each of three rounds and $\eta = \log 2$, the learner
that keeps its expert $j$ with probability $e^{-\eta \ell_t(j)}$ changes its expert after rounds
$0$ and $1$ with probabilities $1/6$ and $2/15$, $3/10$ in total, and its expected loss is $31/30$,
while independent draws from consecutive laws differ with probabilities $1/2$ and $2/5$.** -/
theorem two_experts_three_rounds :
    switchProb (log 2) threeRounds 0 = 1 / 6 ∧ switchProb (log 2) threeRounds 1 = 2 / 15 ∧
      ∑ t ∈ range (threeRounds.length - 1), switchProb (log 2) threeRounds t = 3 / 10 ∧
      dartboardLoss (log 2) threeRounds = 31 / 30 ∧
      freshSwitchProb (log 2) threeRounds 0 = 1 / 2 ∧
      freshSwitchProb (log 2) threeRounds 1 = 2 / 5 := by
  have hlaw := (dartboardLaw_eq_hedgeLaw (log 2) threeRounds).1
  obtain ⟨p00, p01⟩ := hedgeLaw_threeRounds (t := 0) (by norm_num)
  obtain ⟨p10, p11⟩ := hedgeLaw_threeRounds (t := 1) (by norm_num)
  obtain ⟨p20, p21⟩ := hedgeLaw_threeRounds (t := 2) (by norm_num)
  have he : exp (-log 2) = 2⁻¹ := by rw [exp_neg, exp_log (by norm_num)]
  have hk : ∀ t < 3, keepProb (log 2) threeRounds t 0 = 1 / 2 ∧
      keepProb (log 2) threeRounds t 1 = 1 := by
    intro t ht
    interval_cases t <;> norm_num [keepProb, threeRounds, oneZero, he]
  have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have s0 : switchProb (log 2) threeRounds 0 = 1 / 6 := by
    simp only [switchProb, hlaw, Fin.sum_univ_two, e0, e1, sum_singleton, dartboardKernel,
      ↓reduceIte, zero_add, (hk 0 (by norm_num)).1,
      (hk 0 (by norm_num)).2, p00, p01, p10, p11, zero_ne_one, one_ne_zero]
    norm_num
  have s1 : switchProb (log 2) threeRounds 1 = 2 / 15 := by
    simp only [switchProb, hlaw, Fin.sum_univ_two, e0, e1, sum_singleton, dartboardKernel,
      ↓reduceIte, zero_add, (hk 1 (by norm_num)).1, (hk 1 (by norm_num)).2, p10, p11, p20, p21,
      zero_ne_one, one_ne_zero]
    norm_num
  have hlen : threeRounds.length = 3 := rfl
  refine ⟨s0, s1, ?_, ?_, ?_, ?_⟩
  · rw [hlen]
    norm_num [sum_range_succ, s0, s1]
  · have g : ∀ t < 3, threeRounds.getD t 0 = oneZero := by
      intro t ht; interval_cases t <;> rfl
    simp only [dartboardLoss, hlen, sum_range_succ, range_zero, sum_empty, Fin.sum_univ_two,
      hlaw]
    rw [g 0 (by norm_num), g 1 (by norm_num), g 2 (by norm_num)]
    simp only [oneZero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      zero_add, p00, p10, p20]
    norm_num
  · simp only [freshSwitchProb, Fin.sum_univ_two, e0, e1, sum_singleton, p00, p01, p10, p11]
    norm_num
  · simp only [freshSwitchProb, Fin.sum_univ_two, e0, e1, sum_singleton, p10, p11, p20, p21]
    norm_num

/-- **With a single expert the learner never changes its expert.** -/
theorem one_expert (η : ℝ) (ls : List (Fin 1 → ℝ)) (t : ℕ) : switchProb η ls t = 0 := by
  simp [switchProb]

/-- **For $n \ge 1$ experts and the loss $0$ for every expert in every round, the learner never
changes its expert.** -/
theorem zero_losses {n : ℕ} (hn : 0 < n) (η : ℝ) (T t : ℕ) :
    switchProb η (List.replicate T (0 : Fin n → ℝ)) t = 0 := by
  have h := ((switchProb_le_fresh η (List.replicate T (0 : Fin n → ℝ))).2 hn
    (fun ℓ hℓ i j => by rw [List.eq_of_mem_replicate hℓ]; rfl) t ⟨0, hn⟩).2
  have hz : (List.replicate T (0 : Fin n → ℝ)).getD t 0 = 0 := by
    rw [List.getD_eq_getElem?_getD]
    by_cases ht : t < T
    · rw [List.getElem?_replicate_of_lt ht]; rfl
    · rw [List.getElem?_eq_none (by simpa using ht)]; rfl
  rw [h, hz]
  simp

/-- **For $n \ge 1$ experts and one round with losses $\ell$, the learner makes no change and its
expected loss is the average $\frac{1}{n} \sum_i \ell(i)$.** -/
theorem one_round {n : ℕ} (hn : 0 < n) (η : ℝ) (ℓ : Fin n → ℝ) :
    ∑ t ∈ range ([ℓ].length - 1), switchProb η [ℓ] t = 0 ∧
      dartboardLoss η [ℓ] = (∑ i, ℓ i) / n := by
  refine ⟨by simp, ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [dartboardLoss, (dartboardLaw_eq_hedgeLaw η [ℓ]).1, List.length_cons,
    List.length_nil, zero_add, range_one, sum_singleton]
  simp only [hedgeLaw, List.take_zero, weights, total, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  simp only [List.getD_cons_zero, ← mul_sum]
  ring

/-- **For the price $c = 0$, the bound on the loss plus the price of the changes is the Hoeffding
bound of exponential weights: for losses in $[0, 1]$ and $\eta > 0$, their total loss is at most
$L_i + \log n / \eta + \eta T / 8$ for every expert $i$.** -/
theorem price_zero {n : ℕ} {η : ℝ} (hη : 0 < η) {ls : List (Fin n → ℝ)} (hb : Bounded ls)
    (i : Fin n) :
    algLoss η ls (fun _ => 1) ≤ expertLoss i ls + log n / η + η * ls.length / 8 := by
  have h := (loss_add_switches_le hη hb le_rfl i).1
  rw [(dartboardLaw_eq_hedgeLaw η ls).2.1] at h
  simpa using h

end CSLibExtTest.MachineLearning.FewSwitchesHedge
