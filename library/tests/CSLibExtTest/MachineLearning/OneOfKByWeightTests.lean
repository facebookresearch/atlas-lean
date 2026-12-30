/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.OneOfKByWeight
import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import MathlibExt.InformationTheory.GallagerExponent

/-!
# Tests for one of K samples, chosen by its weight

* One draw from the reference $(1/3, 2/3)$ with the weights $(5, 1)$: the chosen answer has the law
  of the reference.
* Equal weights: every number of draws gives the reference, which is also the target.
* Two answers with the reference $(1/2, 1/2)$ and the weights $(3, 1)$: two draws give the law
  $(5/8, 3/8)$, between the reference and the target $(3/4, 1/4)$; the distance $1/8$ is at most the
  bound $3/16$; the mean weight goes from $2$ to $9/4$.
* A rare answer with a huge weight, the reference $(1/100, 99/100)$ and the weights $(10000, 1)$:
  the target gives it at least $99/100$, while $K$ draws choose it with probability at most $K/100$.
* Exponential weights $e^{r/\beta}$: the target is the optimal policy of KL-regularized reward
  maximization with the coefficient $\beta$, and for $\beta > 0$ the mean reward of the chosen
  answer does not decrease with the number of draws.

Every hypothesis is proved.
-/

open Cslib.MachineLearning.OneOfKByWeight Cslib.MachineLearning.KLRegularizedReward Finset
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

namespace OneOfKByWeightTests

/-! ### One candidate -/

-- With one candidate the chosen answer has the law of the reference.
example : chosenLaw ![1 / 3, 2 / 3] ![5, 1] 1 = ![1 / 3, 2 / 3] :=
  (chosenLaw_bounds.1 fun y => by fin_cases y <;> norm_num)

/-! ### Constant weights -/

-- With equal weights every number of candidates gives the reference, which is also the target.
example {p : Fin 3 → ℝ} (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) {c : ℝ} (hc : 0 < c) {K : ℕ}
    (hK : 1 ≤ K) : chosenLaw p (fun _ => c) K = p ∧ targetLaw p (fun _ => c) = p := by
  obtain ⟨-, -, h3⟩ := chosenLaw_bounds (p := p) (w := fun _ => c)
  obtain ⟨-, hsum, hb⟩ := h3 hp hp1 (fun _ => hc) K hK
  have hZ : ∑ y, p y * c = c := by rw [← sum_mul, hp1, one_mul]
  have ht : targetLaw p (fun _ => c) = p := by
    funext y
    simp only [targetLaw, hZ]
    field_simp
  refine ⟨?_, ht⟩
  have hge : ∀ y, p y ≤ chosenLaw p (fun _ => c) K y := by
    intro y
    have h := (hb y).1
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    rw [ht, hZ, show c + (K - 1) * c = K * c by ring, mul_div_assoc,
      div_self (mul_pos (by linarith) hc).ne', mul_one] at h
    exact h
  have h0 : ∑ y, (chosenLaw p (fun _ => c) K y - p y) = 0 := by
    rw [sum_sub_distrib, hsum, hp1, sub_self]
  funext y
  have := (sum_eq_zero_iff_of_nonneg fun y _ => sub_nonneg.mpr (hge y)).1 h0 y (mem_univ y)
  linarith

/-! ### Two answers -/

-- Two answers with the reference `(1/2, 1/2)` and the weights `(3, 1)`: two candidates give the
-- law `(5/8, 3/8)`, between the reference and the target `(3/4, 1/4)`; the distance `1/8` is at
-- most the bound `3/16`, and the mean weight goes from `2` to `9/4`.
example : chosenLaw ![1 / 2, 1 / 2] ![3, 1] 2 = ![5 / 8, 3 / 8] ∧
    targetLaw ![1 / 2, 1 / 2] ![3, 1] = ![3 / 4, 1 / 4] ∧
    tvDist (targetLaw ![1 / 2, 1 / 2] ![3, 1]) (chosenLaw ![1 / 2, 1 / 2] ![3, 1] 2) = 1 / 8 ∧
    (∑ y, targetLaw ![1 / 2, 1 / 2] ![3, 1] y *
      max ((![3, 1] : Fin 2 → ℝ) y / ∑ y', (![1 / 2, 1 / 2] : Fin 2 → ℝ) y' * ![3, 1] y' - 1) 0) /
        (2 : ℕ) = 3 / 16 ∧
    ∑ y, chosenLaw ![1 / 2, 1 / 2] ![3, 1] 1 y * ![3, 1] y = 2 ∧
    ∑ y, chosenLaw ![1 / 2, 1 / 2] ![3, 1] 2 y * ![3, 1] y = 9 / 4 := by
  have hL : chosenLaw ![1 / 2, 1 / 2] ![3, 1] 2 = ![5 / 8, 3 / 8] := by
    funext y
    refine ((chosenLaw_bounds (p := ![1 / 2, 1 / 2]) (w := ![3, 1])).2.1 1 y).trans ?_
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    fin_cases y <;> simp [Fin.sum_univ_two] <;> norm_num
  have hL1 : chosenLaw ![1 / 2, 1 / 2] ![3, 1] 1 = ![1 / 2, 1 / 2] :=
    chosenLaw_bounds.1 fun y => by fin_cases y <;> norm_num
  have ht : targetLaw ![1 / 2, 1 / 2] ![3, 1] = ![3 / 4, 1 / 4] := by
    funext y
    fin_cases y <;> simp [targetLaw, Fin.sum_univ_two] <;> norm_num
  refine ⟨hL, ht, ?_, ?_, ?_, ?_⟩
  · rw [hL, ht, tvDist_eq_sum_abs_sub_div_two, Fin.sum_univ_two]
    norm_num [abs_of_pos]
  · rw [ht]
    simp [Fin.sum_univ_two]
    norm_num
  · rw [hL1, Fin.sum_univ_two]
    norm_num
  · rw [hL, Fin.sum_univ_two]
    norm_num

/-! ### A rare answer with a huge weight -/

-- The rare answer has the target probability at least `99/100`, but `K` candidates choose it with
-- probability at most `K/100`.
example {K : ℕ} (hK : 1 ≤ K) :
    99 / 100 ≤ targetLaw ![1 / 100, 99 / 100] ![10000, 1] 0 ∧
      chosenLaw ![1 / 100, 99 / 100] ![10000, 1] K 0 ≤ K / 100 := by
  refine ⟨?_, ?_⟩
  · simp [targetLaw, Fin.sum_univ_two]
    norm_num
  · have h := (((chosenLaw_bounds (p := (![1 / 100, 99 / 100] : Fin 2 → ℝ))
      (w := ![10000, 1])).2.2 (fun y => by fin_cases y <;> norm_num)
      (by simp [Fin.sum_univ_two]; norm_num) (fun y => by fin_cases y <;> norm_num) K hK).2.2 0).2
    simpa [div_eq_mul_inv, mul_comm] using h

/-! ### Exponential weights -/

-- With the weights `exp (r / β)` the target is the optimal policy of KL-regularized reward
-- maximization with the coefficient `β`, and for `β > 0` the mean reward of the chosen answer does
-- not decrease with the number of candidates.
example {Y : Type*} [Fintype Y] [DecidableEq Y] (μ : PMF Y) (r : Y → ℝ) {β : ℝ} (hβ : 0 < β)
    {K K' : ℕ} (hK : 1 ≤ K) (hKK' : K ≤ K') :
    (∀ y, targetLaw (fun y => (μ y).toReal) (fun y => Real.exp (r y / β)) y =
      (optimalPolicy (fun q : Unit × Y => r q.2) (fun _ => μ) β () y).toReal) ∧
    ∑ y, chosenLaw (fun y => (μ y).toReal) (fun y => Real.exp (r y / β)) K y * r y ≤
      ∑ y, chosenLaw (fun y => (μ y).toReal) (fun y => Real.exp (r y / β)) K' y * r y := by
  refine ⟨fun y => by rw [optimalPolicy_toReal]; rfl, ?_⟩
  refine chosenLaw_mean_mono (fun y => ENNReal.toReal_nonneg) (sum_toReal_eq_one μ)
    (fun y => Real.exp_pos _) (fun y y' h => ?_) hK hKK'
  have := Real.exp_lt_exp.mp h
  exact le_of_lt ((div_lt_div_iff_of_pos_right hβ).mp this)

end OneOfKByWeightTests
