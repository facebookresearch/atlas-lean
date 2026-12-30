/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.RewardPerDivergence

@[expose] public section

/-!
# Tests for what a small change of the logits buys

The numerical examples prove their stated numerical assumptions; the uniform-policy example assumes
a positive variance of the reward.

* For two answers and the reward $(1, 0)$, the policy gradient reaches the share $1$ of the best
  rate for every softmax policy.
* Shares $3/4$ and $1/4$ of the wrong mass and $p = 1/100$: $\rho^2 = 169/469$.
* A constant direction has variance $0$ and covariance $0$ with every reward.
* For the uniform policy and a reward of positive variance, the policy gradient reaches the best
  rate.
* Two answers with equal logits, $d = r = (1, 0)$: the derivative of the expected reward is $1/4$.
* Shares $3/4$ and $1/4$: the share of the best rate tends to $0$ as $p \to 0$.
-/

open Finset Real Filter Topology
open Cslib.MachineLearning.VerifiableRewards.RewardPerDivergence
open MathlibExt.Probability.FiniteProbability

namespace CSLibExtTest.MachineLearning.VerifiableRewards.RewardPerDivergence

/-- For every softmax policy on two answers and the reward $(1, 0)$, the share of the best rate
reached by the policy gradient is $1$. -/
example (z : Fin 2 → ℝ) :
    let q := softmax z
    let r : Fin 2 → ℝ := ![1, 0]
    let g := fun y => q y * (r y - ∑ x, q x * r x)
    covariance q g r / √(variance q g) / √(variance q r) = 1 := by
  intro q r g
  have hr : ∀ y, r y = if y = 0 then 1 else 0 := fun y => by fin_cases y <;> simp [r]
  obtain ⟨-, hgrad⟩ := logit_gradient z r
  have hbest := (hgrad 0 hr).2 fun w w' hw hw' => by
    fin_cases w <;> fin_cases w' <;> simp_all
  obtain ⟨-, -, h3, -, -, -⟩ := one_right_answer z r 0 hr
  have hp0 : 0 < softmax z 0 := softmax_pos z 0
  have hp1 : softmax z 0 < 1 := by
    have := sum_softmax z
    rw [Fin.sum_univ_two] at this
    linarith [softmax_pos z 1]
  have hVr : 0 < variance q r := by
    simp only [q] at h3 ⊢
    rw [h3]
    nlinarith
  obtain ⟨-, -, heq⟩ := reward_per_divergence z r g
  rw [(heq hVr).2 hbest]
  exact div_self (Real.sqrt_pos.2 hVr).ne'

/-- For the law $(1/100, (3/4)(99/100), (1/4)(99/100))$, the reward $(1, 0, 0)$ and the policy
gradient $g$, $\mathrm{Cov}(g, r)^2/(\mathrm{Var}(g)\mathrm{Var}(r)) = 169/469$. -/
example :
    let q : Fin 3 → ℝ := ![1 / 100, 3 / 4 * (99 / 100), 1 / 4 * (99 / 100)]
    let r : Fin 3 → ℝ := ![1, 0, 0]
    let g := fun y => q y * (r y - 1 / 100)
    covariance q g r ^ 2 / (variance q g * variance q r) = 169 / 469 := by
  intro q r g
  simp only [covariance, variance, expectation, Fin.sum_univ_three, q, r, g,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

/-- For a softmax policy on a nonempty finite set, a constant direction has variance $0$ and
covariance $0$ with every reward. -/
example {Y : Type*} [Fintype Y] [Nonempty Y] (z r : Y → ℝ) (c : ℝ) :
    variance (softmax z) (fun _ => c) = 0 ∧ covariance (softmax z) (fun _ => c) r = 0 := by
  have hq := sum_softmax z
  constructor <;> simp only [variance, covariance, expectation, ← sum_mul, hq, one_mul, sub_self,
    mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero]

/-- For the uniform policy on a nonempty finite set and a reward of positive variance, the policy
gradient reaches the best rate $\sqrt{\mathrm{Var}(r)}$. -/
example {Y : Type*} [Fintype Y] [Nonempty Y] (r : Y → ℝ) (y₀ : Y)
    (hr : 0 < variance (softmax 0) r) :
    let g := fun y => softmax 0 y * (r y - ∑ x, softmax 0 x * r x)
    covariance (softmax 0) g r / √(variance (softmax 0) g) = √(variance (softmax 0) r) := by
  intro g
  have hconst : ∀ y, softmax (0 : Y → ℝ) y = softmax 0 y₀ := fun y => by simp [softmax]
  obtain ⟨-, -, heq⟩ := reward_per_divergence 0 r g
  refine (heq hr).2 ⟨softmax 0 y₀, -(softmax 0 y₀ * ∑ x, softmax 0 x * r x),
    softmax_pos 0 y₀, fun y => ?_⟩
  simp only [g, hconst y]
  ring

/-- For two answers with logits $0$ and the direction and reward $(1, 0)$, the expected reward has
derivative $1/4$ at $0$. -/
example : HasDerivAt (fun s : ℝ => ∑ y, softmax (0 + s • ![1, 0]) y * ![(1 : ℝ), 0] y)
    (1 / 4) 0 := by
  have h := (first_order (0 : Fin 2 → ℝ) ![1, 0] ![1, 0]).1
  have hv : covariance (softmax (0 : Fin 2 → ℝ)) ![1, 0] ![1, 0] = 1 / 4 := by
    simp only [covariance, expectation, Fin.sum_univ_two, softmax, Pi.zero_apply, exp_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rwa [hv] at h

/-- For two wrong answers with shares $3/4$ and $1/4$ of the wrong mass, the share of the best rate
reached by the policy gradient tends to $0$ as $p \to 0$, $p > 0$. -/
example :
    let q : ℝ → Fin 3 → ℝ := fun p => ![p, 3 / 4 * (1 - p), (1 - 3 / 4) * (1 - p)]
    let r : Fin 3 → ℝ := ![1, 0, 0]
    Tendsto (fun p => covariance (q p) (fun y => q p y * (r y - p)) r /
        √(variance (q p) (fun y => q p y * (r y - p))) /
        √(variance (q p) r)) (𝓝[>] 0) (𝓝 0) :=
  (rare_right_answer (c := 3 / 4) (by norm_num) (by norm_num)).1 (by norm_num)

end CSLibExtTest.MachineLearning.VerifiableRewards.RewardPerDivergence
