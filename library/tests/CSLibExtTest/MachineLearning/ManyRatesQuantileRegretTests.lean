/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ManyRatesQuantileRegret
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for second-order quantile regret with many learning rates

* One expert with prior mass `1` and `m ≥ 1`: the learner plays it with weight `1`, its loss is the
  expert's loss and every cumulative regret is `0`.
* For a prior law and losses in `[0, 1]`, the regret averaged under the prior is at most `η` times
  the average squared regret plus `log m / η` for every grid rate `η`.
* Two experts with the uniform prior, one rate (`m = 1`), the losses `(1, 0)` and then `(1, 1)`: the
  learner plays `(1/2, 1/2)` and then puts the weight `1/(1 + e^{-1/2})` on the second expert, loses
  `3/2` in total, and its regrets after the two rounds are `-1/2` and `1/2`, with squared regrets
  `1/4`.
* An expert of prior weight `0` gets weight `0` in every round.
* Two experts with the uniform prior, one rate and losses `(0, 1)` in every round: the learner's
  total loss is at most `4 log 2`, whatever the number of rounds.
* The set form of the tuned bound for `m = 2`, assuming a prior law, losses in `[0, 1]`, at most
  `16` rounds and a set of positive prior mass.
-/

namespace CSLibExtTest.MachineLearning.ManyRatesQuantileRegret

open Cslib.MachineLearning.ManyRatesQuantileRegret Finset Real

/-- **With a single expert and $m \ge 1$ rates, the learner plays the expert with weight $1$, its
total loss is the expert's loss and its cumulative regret is $0$.** -/
theorem one_expert {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ → Unit → ℝ) (T : ℕ) :
    strategy (fun _ => 1) m ℓ T () = 1 ∧
      learnerLoss (fun _ => 1) m ℓ T = ∑ t ∈ range T, ℓ t () ∧
      regret (fun _ => 1) m ℓ T () = 0 := by
  obtain ⟨hR, -, hlaw⟩ := strategy_and_regrets (fun _ : Unit => (1 : ℝ)) m ℓ
  have hone : ∀ t, strategy (fun _ => 1) m ℓ t () = 1 := fun t => by
    simpa using (hlaw (fun _ => zero_le_one) (by simp) hm t).2
  have hL : learnerLoss (fun _ => 1) m ℓ T = ∑ t ∈ range T, ℓ t () := by
    simp [learnerLoss, hone]
  exact ⟨hone T, hL, by rw [hR, hL, sub_self]⟩

/-- **For a prior law $p$, losses in $[0, 1]$ and every rate $\eta$ of the grid, the average regret
weighted by $p$ is at most $\eta$ times the average squared regret plus $\log m / \eta$.** This is
the group of all experts, of prior mass $1$. -/
theorem all_experts {K : Type*} [Fintype K] {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) {m : ℕ} {ℓ : ℕ → K → ℝ} {T : ℕ}
    (hℓ : ∀ t < T, ∀ k, ℓ t k ∈ Set.Icc (0 : ℝ) 1) {i : ℕ} (hi : i < m) :
    ∑ k, p k * regret p m ℓ T k ≤
      rate i * ∑ k, p k * sqRegret p m ℓ T k + log m / rate i := by
  have h := (regret_le_every_rate hp0 hp1 hℓ hi).2 univ (by rw [hp1]; exact one_pos)
  simpa [hp1] using h

/-- The uniform prior on two experts. -/
noncomputable def halves : Fin 2 → ℝ := fun _ => 1 / 2

/-- The losses `(1, 0)` in round `0` and `(1, 1)` afterwards. -/
noncomputable def twoRounds : ℕ → Fin 2 → ℝ := fun t k => if t = 0 then ![1, 0] k else 1

/-- **For two experts with the uniform prior, one rate, and the losses $(1, 0)$ and then $(1, 1)$,
the learner plays $(1/2, 1/2)$ in round $0$ and puts the weight $1/(1 + e^{-1/2})$ on the second
expert in round $1$; after the two rounds its total loss is $3/2$, its regrets are $-1/2$ and
$1/2$ and its squared regrets are $1/4$.** -/
theorem two_experts_two_rounds :
    strategy halves 1 twoRounds 0 0 = 1 / 2 ∧ strategy halves 1 twoRounds 0 1 = 1 / 2 ∧
      strategy halves 1 twoRounds 1 1 = 1 / (1 + exp (-1 / 2)) ∧
      learnerLoss halves 1 twoRounds 2 = 3 / 2 ∧
      regret halves 1 twoRounds 2 0 = -1 / 2 ∧ regret halves 1 twoRounds 2 1 = 1 / 2 ∧
      sqRegret halves 1 twoRounds 2 0 = 1 / 4 ∧ sqRegret halves 1 twoRounds 2 1 = 1 / 4 := by
  have hr : rate 0 = 1 / 2 := by norm_num [rate]
  have s0 : ∀ k, strategy halves 1 twoRounds 0 k = 1 / 2 := by
    intro k
    simp [strategy, weight, regret, sqRegret, state, halves, hr]
  -- the regrets after the first round
  have h1R : regret halves 1 twoRounds 1 = ![-1 / 2, 1 / 2] := by
    funext k
    fin_cases k <;> norm_num [regret, state, weight, halves, twoRounds, Fin.sum_univ_two, hr]
  have h1V : sqRegret halves 1 twoRounds 1 = ![1 / 4, 1 / 4] := by
    funext k
    fin_cases k <;> simp [sqRegret, state, weight, halves, twoRounds, Fin.sum_univ_two, hr] <;>
      norm_num
  have s1 : strategy halves 1 twoRounds 1 1 = 1 / (1 + exp (-1 / 2)) := by
    simp only [strategy, h1R, h1V, weight, halves, Fin.sum_univ_two, range_one, sum_singleton,
      hr]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e : exp (1 / 2 * (-1 / 2) - (1 / 2) ^ 2 * (1 / 4)) =
        exp (-1 / 2) * exp (1 / 2 * (1 / 2) - (1 / 2) ^ 2 * (1 / 4)) := by
      rw [← exp_add]; norm_num
    rw [e]
    have hpos := exp_pos (1 / 2 * (1 / 2) - (1 / 2 : ℝ) ^ 2 * (1 / 4))
    field_simp
    ring
  -- the second round has equal losses, so it changes no regret
  have hsum1 : ∑ j, strategy halves 1 twoRounds 1 j = 1 :=
    ((strategy_and_regrets halves 1 twoRounds).2.2 (fun _ => by norm_num [halves])
      (by norm_num [halves]) le_rfl 1).2
  have hloss1 : ∑ j, strategy halves 1 twoRounds 1 j * twoRounds 1 j = 1 := by
    simp [twoRounds, hsum1]
  have hL : learnerLoss halves 1 twoRounds 2 = 3 / 2 := by
    rw [learnerLoss, sum_range_succ, sum_range_one]
    change ∑ k, strategy halves 1 twoRounds 0 k * twoRounds 0 k +
      ∑ j, strategy halves 1 twoRounds 1 j * twoRounds 1 j = 3 / 2
    rw [hloss1]
    simp [s0, twoRounds, Fin.sum_univ_two]
    norm_num
  have hR := (strategy_and_regrets halves 1 twoRounds).1 2
  have hV := (strategy_and_regrets halves 1 twoRounds).2.1 2
  refine ⟨s0 0, s0 1, s1, hL, ?_, ?_, ?_, ?_⟩
  · rw [hR, hL]; simp [twoRounds]; norm_num
  · rw [hR, hL]; simp [twoRounds, sum_range_succ]; norm_num
  · rw [hV, sum_range_succ, sum_range_one, hloss1]
    simp [s0, twoRounds, Fin.sum_univ_two]; norm_num
  · rw [hV, sum_range_succ, sum_range_one, hloss1]
    simp [s0, twoRounds, Fin.sum_univ_two]; norm_num

/-- **An expert of prior weight $0$ gets weight $0$ in every round.** -/
theorem zero_prior_weight {K : Type*} [Fintype K] (p : K → ℝ) (m : ℕ) (ℓ : ℕ → K → ℝ) (t : ℕ)
    {k : K} (hk : p k = 0) : strategy p m ℓ t k = 0 := by
  simp [strategy, weight, hk]

/-- The losses `0` for the first expert and `1` for the second, in every round. -/
noncomputable def firstRight : ℕ → Fin 2 → ℝ := fun _ => ![0, 1]

/-- **For two experts with the uniform prior and one rate, if the first expert has loss $0$ and
the second loss $1$ in every round, the learner's total loss is at most $4 \log 2$ for every number
of rounds.** -/
theorem first_has_zero_loss (T : ℕ) : learnerLoss halves 1 firstRight T ≤ 4 * log 2 := by
  have hℓ : ∀ t < T, ∀ k, firstRight t k ∈ Set.Icc (0 : ℝ) 1 := by
    intro t _ k; fin_cases k <;> norm_num [firstRight]
  have h := (learnerLoss_le_of_zero_losses (p := halves) (fun _ => by norm_num [halves])
    (by norm_num [halves]) le_rfl hℓ).2 {0} (by norm_num [halves])
    (fun k hk t _ => by rw [mem_singleton.1 hk]; rfl)
  have e : log (1 / ∑ k ∈ ({0} : Finset (Fin 2)), halves k) = log 2 := by norm_num [halves]
  have e2 : log ((1 : ℕ) : ℝ) = 0 := by simp
  rw [e, e2, add_zero] at h
  exact h

/-- **For a prior law $p$, losses in $[0, 1]$ and at most $16$ rounds, the learner with the rates
$1/2$ and $1/4$ has average regret over a set $S$ of prior mass $p(S) > 0$ at most
$\max(\tfrac{5}{2} \sqrt{\bar V A}, 4 A)$, with $A = \log(1/p(S)) + \log 2$ and $\bar V$ the
average squared regret over $S$.** -/
theorem two_rates {K : Type*} [Fintype K] {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) {ℓ : ℕ → K → ℝ} {T : ℕ} (hT : T ≤ 16)
    (hℓ : ∀ t < T, ∀ k, ℓ t k ∈ Set.Icc (0 : ℝ) 1) (S : Finset K) (hS : 0 < ∑ k ∈ S, p k) :
    (∑ k ∈ S, p k * regret p 2 ℓ T k) / ∑ k ∈ S, p k ≤
      max (5 / 2 * √((∑ k ∈ S, p k * sqRegret p 2 ℓ T k) / (∑ k ∈ S, p k) *
          (log (1 / ∑ k ∈ S, p k) + log 2)))
        (4 * (log (1 / ∑ k ∈ S, p k) + log 2)) := by
  have h := (regret_le_tuned hp0 hp1 le_rfl (by norm_num; omega) hℓ).2 S hS
  simpa using h

end CSLibExtTest.MachineLearning.ManyRatesQuantileRegret
