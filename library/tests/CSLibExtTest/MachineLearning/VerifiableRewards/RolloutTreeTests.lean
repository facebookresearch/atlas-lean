/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.RolloutTree

/-!
# Tests for trees of rollouts

Texts of two parts with values in `Bool`: a fair first part, after which the second part is `true`
with probability `1/2 + d` or `1/2 - d`, and the reward `1` when the second part is `true`. Then the
two stages decide `d²` and `1/4 - d²` of the variance. The examples check: the numbers `1/16` and
`3/16` for `d = 1/4`; the mean and the variance of the tree with branching numbers `(1, 2)`; that
the two stages decide the whole variance; independent texts; one split that helps and one that
hurts; that every split helps when the first part decides nothing (`d = 0`); the numbers of the
Reading of the module for `d = √5/10`, including the bound reached with six continuations; and the
sibling credits and the credits along a branch.
-/

open Finset MathlibExt.Probability.FiniteProbability
open Cslib.MachineLearning.VerifiableRewards.RolloutTree

namespace Cslib.MachineLearning.VerifiableRewards.RolloutTreeTests

-- A coin that shows `true` with probability `p`.
private noncomputable def coin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (if c then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add h0 (by linarith)]
    simp)

private theorem coin_toReal (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : Bool) :
    (coin p h0 h1 c).toReal = if c then p else 1 - p := by
  simp only [coin, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal]
  split_ifs <;> linarith

-- The reward of the tests: `1` when the second part is `true`.
private def reward : List Bool → ℝ
  | [_, c] => if c then 1 else 0
  | _ => 0

-- A model with a fair first part, after which the second part is `true` with probability
-- `1/2 + d` after `true` and `1/2 - d` after `false`.
private noncomputable def model (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) : List Bool → PMF Bool
  | [a] => coin (if a then 1 / 2 + d else 1 / 2 - d) (by split_ifs <;> linarith)
      (by split_ifs <;> linarith)
  | _ => coin (1 / 2) (by norm_num) (by norm_num)

private theorem model_nil (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) (c : Bool) :
    (model d hd hd' [] c).toReal = 1 / 2 := by
  simp only [model, coin_toReal]
  split_ifs <;> norm_num

private theorem model_one (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) (a c : Bool) :
    (model d hd hd' [a] c).toReal =
      if c then (if a then 1 / 2 + d else 1 / 2 - d)
        else 1 - (if a then 1 / 2 + d else 1 / 2 - d) := by
  simp only [model, coin_toReal]

-- The expected reward after the first part.
private theorem futureValue_one (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) (a : Bool) :
    futureValue 1 (fun w ↦ model d hd hd' (a :: w)) (fun w ↦ reward (a :: w)) =
      if a then 1 / 2 + d else 1 / 2 - d := by
  cases a <;> simp [futureValue, model_one, reward]

private theorem futureValue_two (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) :
    futureValue 2 (model d hd hd') reward = 1 / 2 := by
  rw [futureValue]
  simp only [futureValue_one, Fintype.sum_bool, model_nil]
  simp
  ring

private theorem stageVariance_first (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) :
    stageVariance 2 0 (model d hd hd') reward = d ^ 2 := by
  simp only [stageVariance, futureValue_one, Fintype.sum_bool, model_nil]
  have h := futureValue_two d hd hd'
  simp only [Nat.reduceAdd] at h ⊢
  rw [h]
  simp
  ring

private theorem stageVariance_second (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) :
    stageVariance 2 1 (model d hd hd') reward = 1 / 4 - d ^ 2 := by
  simp only [stageVariance, Fintype.sum_bool, model_nil]
  simp only [futureValue, Fintype.sum_bool, model_one, reward]
  simp
  ring

/-- With the probabilities $3/4$ and $1/4$ after the first part, the two stages decide $1/16$ and
$3/16$ of the variance. -/
example : stageVariance 2 0 (model (1 / 4) (by norm_num) (by norm_num)) reward = 1 / 16 ∧
    stageVariance 2 1 (model (1 / 4) (by norm_num) (by norm_num)) reward = 3 / 16 := by
  rw [stageVariance_first, stageVariance_second]
  norm_num

/-- `mean_and_variance`, items 2 and 3: with one beginning continued twice, the mean reward is
unbiased, $1/2$, and has variance $1/16 + 3/32$. -/
example : expectation (treeWeight [1, 2] (model (1 / 4) (by norm_num) (by norm_num)))
      (treeMean [1, 2] reward) = 1 / 2 ∧
    variance (treeWeight [1, 2] (model (1 / 4) (by norm_num) (by norm_num)))
      (treeMean [1, 2] reward) = 1 / 16 + 3 / 32 := by
  obtain ⟨-, -, h1, h2, -⟩ := mean_and_variance (model (1 / 4) (by norm_num) (by norm_num))
    reward [1, 2] (by simp)
  refine ⟨by rw [h1]; exact futureValue_two _ _ _, ?_⟩
  rw [h2]
  simp only [List.length_cons, List.length_nil]
  simp [stageVariance_first, stageVariance_second]
  norm_num

/-- `mean_and_variance`, item 4: the two stages decide the whole variance $1/4$ of a reward of mean
$1/2$, for every probability $1/2 \pm d$ after the first part. -/
example (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) :
    variance (treeWeight [1, 1] (model d hd hd')) (treeMean [1, 1] reward) = 1 / 4 := by
  have h := (mean_and_variance (model d hd hd') reward [1, 1] (by simp)).2.2.2.2
  simp only [List.length_cons, List.length_nil, List.replicate] at h
  rw [← h]
  simp [stageVariance_first, stageVariance_second]

/-- `mean_and_variance`, item 3, for texts of two parts and three independent texts: the variance
is the variance $1/4$ of one reward divided by $3$. -/
example (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) :
    variance (treeWeight [3, 1] (model d hd hd')) (treeMean [3, 1] reward) = 1 / 4 / 3 := by
  rw [(mean_and_variance (model d hd hd') reward [3, 1] (by simp)).2.2.2.1]
  simp only [List.length_cons, List.length_nil]
  simp [stageVariance_first, stageVariance_second]
  ring

/-- `split_helps_iff`, item 3, with the probabilities $3/4$ and $1/4$ and equal costs: two
continuations per beginning help, four continuations hurt. -/
example (m N : ℕ) (hm : 0 < m) (hN : 0 < N) :
    let q := model (1 / 4) (by norm_num) (by norm_num)
    (1 * m + 1 * (m * 2)) * variance (treeWeight [m, 2] q) (treeMean [m, 2] reward) <
        (1 * N + 1 * N) * variance (treeWeight [N, 1] q) (treeMean [N, 1] reward) ∧
      ¬ (1 * m + 1 * (m * 4)) * variance (treeWeight [m, 4] q) (treeMean [m, 4] reward) <
        (1 * N + 1 * N) * variance (treeWeight [N, 1] q) (treeMean [N, 1] reward) := by
  intro q
  have h2 := (split_helps_iff q reward hm (le_refl 2) hN one_pos one_pos).2.2.1
  have h4 := (split_helps_iff q reward hm (by norm_num : 2 ≤ 4) hN one_pos one_pos).2.2.1
  simp only [Nat.cast_ofNat] at h2 h4
  rw [h2, h4, stageVariance_first, stageVariance_second]
  norm_num

/-- `split_helps_iff`, item 3: when the first part decides nothing ($d = 0$), every number
$k \ge 2$ of continuations helps, for all costs $\ell_1, \ell_2 > 0$. -/
example (m k N : ℕ) (hm : 0 < m) (hk : 2 ≤ k) (hN : 0 < N) (ℓ₁ ℓ₂ : ℝ) (hℓ₁ : 0 < ℓ₁)
    (hℓ₂ : 0 < ℓ₂) :
    let q := model 0 le_rfl (by norm_num)
    (ℓ₁ * m + ℓ₂ * (m * k)) * variance (treeWeight [m, k] q) (treeMean [m, k] reward) <
        (ℓ₁ * N + ℓ₂ * N) * variance (treeWeight [N, 1] q) (treeMean [N, 1] reward) := by
  intro q
  rw [(split_helps_iff q reward hm hk hN hℓ₁ hℓ₂).2.2.1, stageVariance_first,
    stageVariance_second]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, sub_zero]
  positivity

-- The numbers of the Reading: `d = √5 / 10`.
private theorem sqrt_five_div_ten_le : √5 / 10 ≤ 1 / 2 := by
  have : √5 ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

/-- `split_helps_iff`, items 1 to 3, with the numbers of the Reading: probabilities
$1/2 \pm \sqrt{5}/10$ after the first part, costs $900$ and $100$; six continuations per beginning
give cost times variance $125$, independent texts give $250$, and every number of continuations
from $2$ to $35$ helps. -/
example (m N : ℕ) (hm : 0 < m) (hN : 0 < N) :
    let q := model (√5 / 10) (by positivity) sqrt_five_div_ten_le
    (900 * m + 100 * (m * 6)) * variance (treeWeight [m, 6] q) (treeMean [m, 6] reward) = 125 ∧
      (900 * N + 100 * N) * variance (treeWeight [N, 1] q) (treeMean [N, 1] reward) = 250 ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ 35 →
        (900 * m + 100 * (m * k)) * variance (treeWeight [m, k] q) (treeMean [m, k] reward) <
          (900 * N + 100 * N) * variance (treeWeight [N, 1] q) (treeMean [N, 1] reward) := by
  intro q
  have e : (√5 / 10) ^ 2 = 1 / 20 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h := split_helps_iff q reward hm (by norm_num : 2 ≤ 6) hN (by norm_num : (0 : ℝ) < 900)
    (by norm_num : (0 : ℝ) < 100)
  simp only [Nat.cast_ofNat] at h
  rw [stageVariance_first, stageVariance_second, e] at h
  refine ⟨by rw [h.1]; norm_num, by rw [h.2.1]; norm_num, fun k hk2 hk35 ↦ ?_⟩
  rw [(split_helps_iff q reward hm hk2 hN (by norm_num : (0 : ℝ) < 900)
    (by norm_num : (0 : ℝ) < 100)).2.2.1, stageVariance_first, stageVariance_second, e]
  have hk : (k : ℝ) ≤ 35 := by exact_mod_cast hk35
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  linarith

/-- `cost_mul_variance_ge`, item 2, with the numbers of the Reading: the bound
$(\sqrt{900} \sigma_1 + \sqrt{100} \sigma_2)^2 = 125$ is reached by one first part and six second
parts. -/
example :
    let q := model (√5 / 10) (by positivity) sqrt_five_div_ten_le
    (900 * 1 + 100 * 6) * (stageVariance 2 0 q reward / 1 + stageVariance 2 1 q reward / 6) =
      (√900 * √(stageVariance 2 0 q reward) + √100 * √(stageVariance 2 1 q reward)) ^ 2 := by
  intro q
  have h := (cost_mul_variance_ge q reward [1, 6] (by simp) ![900, 100]
    (fun h ↦ by fin_cases h <;> norm_num)).2 ![1, 6] (fun h ↦ by fin_cases h <;> norm_num)
  have hv : stageVariance 2 1 q reward = 1 / 4 - (√5 / 10) ^ 2 := stageVariance_second _ _ _
  have hu : stageVariance 2 0 q reward = (√5 / 10) ^ 2 := stageVariance_first _ _ _
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : √(stageVariance 2 0 q reward) = √5 / 10 := by
    rw [hu, Real.sqrt_sq (by positivity)]
  have hs2 : √(stageVariance 2 1 q reward) = √5 / 5 := by
    rw [hv, show (1 : ℝ) / 4 - (√5 / 10) ^ 2 = (√5 / 5) ^ 2 by nlinarith [h5],
      Real.sqrt_sq (by positivity)]
  have hc := h.2.2 ⟨√5 / 300, fun h ↦ by
    fin_cases h
    · change √(stageVariance 2 0 q reward) = √5 / 300 * √900 * 1
      rw [hs1, show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    · change √(stageVariance 2 1 q reward) = √5 / 300 * √100 * 6
      rw [hs2, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring⟩
  change (∑ h : Fin 2, ![900, 100] h * ![1, 6] h) *
      ∑ h : Fin 2, stageVariance 2 h q reward / ![1, 6] h =
    (∑ h : Fin 2, √(![900, 100] h) * √(stageVariance 2 h q reward)) ^ 2 at hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one] at hc
  exact hc

/-- `sibling_credit_mean`, both items, with the probabilities $3/4$ and $1/4$ after a fair first
part, chosen as the softmax of the logits $0$: with two beginnings each continued once, the mean of
the credit of the first child on the event that its part is `true` is $1/2 \cdot (3/4 - 1/2) = 1/8$,
and so is the mean of the averaged credits. -/
example :
    let q := model (1 / 4) (by norm_num) (by norm_num)
    expectation (treeWeight [2, 1] q)
        (fun τ ↦ if (τ 0).1 = true then siblingCredit 2 [1] reward τ 0 else 0) = 1 / 8 ∧
      expectation (treeWeight [2, 1] q) (fun τ ↦ (∑ i, siblingCredit 2 [1] reward τ i *
        ((if (τ i).1 = true then 1 else 0) - Real.softmax 0 true)) / 2) = 1 / 8 := by
  intro q
  have hθ : ∀ a, (q [] a).toReal = Real.softmax 0 a := fun a ↦ by
    rw [model_nil]
    simp [Real.softmax]
  have h := sibling_credit_mean q reward (le_refl 2) [1] (by simp)
  simp only [q] at h hθ ⊢
  have h1 := h.1 0 true
  have h2 := (h.2 0 hθ).1 true
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, futureValue_one,
    futureValue_two, model_nil, ite_true, Nat.cast_ofNat] at h1 h2
  refine ⟨by rw [h1]; norm_num, by rw [h2, ← hθ true, model_nil]; norm_num⟩

/-- `credits_add_up`, items 2 and 3: with the probabilities $3/4$ and $1/4$ after a fair first
part and two beginnings each continued once, the mean of $M_1 - M$ on the event that the first part
of the first child is `true` is $(1 - 1/2) \cdot 1/8 = 1/16$; and along the first branch of a tree
whose root has one child the credits add up to the reward minus the mean, here $0$. -/
example :
    let q := model (1 / 4) (by norm_num) (by norm_num)
    expectation (treeWeight [2, 1] q) (fun τ ↦ if (τ 0).1 = true then
        treeMean [1] (fun w ↦ reward ((τ 0).1 :: w)) (τ 0).2 - treeMean [2, 1] reward τ else 0) =
      1 / 16 ∧
    branchCredits [1, 1] reward (fun _ ↦ (true, fun _ ↦ (true, PUnit.unit))) (0, 0, PUnit.unit) =
      0 := by
  intro q
  have h := credits_add_up q reward (le_refl 2) [1] (by simp)
  simp only [q] at h ⊢
  have h2 := h.2.1 0 true
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, futureValue_one,
    futureValue_two, model_nil, ite_true, Nat.cast_ofNat] at h2
  refine ⟨by rw [h2]; norm_num, ?_⟩
  refine (h.2.2 [1, 1] reward _ _).trans ?_
  simp [branchText, treeMean, reward]

end Cslib.MachineLearning.VerifiableRewards.RolloutTreeTests
