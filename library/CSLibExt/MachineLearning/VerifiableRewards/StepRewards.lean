/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Rewards for the whole answer or for each step

An answer has `L` steps; step `j` is right with probability `q_j = σ(θ_j) = 1 / (1 + e^{-θ_j})`,
independently of the others, with one parameter per step, and the answer is right if all the steps
are, with probability `P = ∏_j q_j`. With a reward for the final answer only, exact gradient ascent
on `P` moves step `j` by `η P (1 - q_j)`: the gradient of a step is damped by the probability
`∏_{i ≠ j} q_i` that all the other steps are right. With a reward for each step, gradient ascent on
`∑_j q_j` moves step `j` by `η q_j (1 - q_j)`, without that factor. In this tabular model, with a
step size `η > 0`:

* with the outcome reward, `1 / P_n ≥ 1 / P_0 - η L n` after `n` iterations, so reaching `P ≥ 1/2`
  from `P_0` takes at least `(1 / P_0 - 2) / (η L)` iterations, a number exponential in `L` when all
  steps start from the same probability less than `1`;
* with step rewards, each `q_j` is nondecreasing, and while `q_j ≤ 1/2` the value `1 / q_j`
  decreases by at least `c = (η / 4) / (1 + η / 4)` per iteration, so every `q_j` exceeds `1/2`
  after `n` iterations as soon as `n c ≥ 1 / q_{0,j}` for every `j`, whatever `L`. Then `P ≥ 1/2`
  after `m` more iterations for every `m` with `m η ≥ 8 L`: a number linear in `L`.

The comparison is between exact gradients in this tabular model, where the answer is right exactly
when all its steps are.

## Statements

* `stepRewards_gradients`: the two gradients and their ratio.
* `outcomeReward_steps_ge`: the lower bound for the outcome reward.
* `stepRewards_steps_le`: the upper bound for step rewards.

## References

* J. Uesato, N. Kushman, R. Kumar, F. Song, N. Siegel, L. Wang, A. Creswell, G. Irving and I.
  Higgins, *Solving Math Word Problems with Process- and Outcome-based Feedback*, 2022 (not read;
  unverified).
-/

@[expose] public section

open Finset Real

namespace Cslib.MachineLearning.VerifiableRewards

/-! ### The logistic function -/

-- `1/σ(θ) = 1 + e^{-θ}`.
private theorem inv_sigmoid (θ : ℝ) : 1 / sigmoid θ = 1 + Real.exp (-θ) := by
  rw [sigmoid_def, one_div, inv_inv]

-- `σ(θ) = e^θ / (1 + e^θ)`.
private theorem sigmoid_eq_odds (θ : ℝ) : sigmoid θ = Real.exp θ / (1 + Real.exp θ) := by
  rw [sigmoid_def, Real.exp_neg]
  field_simp
  ring

-- A step `δ ≥ 0` multiplies `σ` by at most `e^δ`.
private theorem sigmoid_add_le (θ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sigmoid (θ + δ) ≤ sigmoid θ * Real.exp δ := by
  have h1 := sigmoid_pos (θ + δ)
  have h2 := sigmoid_pos θ
  have hi : 1 / (sigmoid θ * Real.exp δ) ≤ 1 / sigmoid (θ + δ) := by
    rw [← div_div, inv_sigmoid, inv_sigmoid, neg_add, Real.exp_add]
    rw [div_le_iff₀ (Real.exp_pos δ)]
    have : 1 ≤ Real.exp δ := Real.one_le_exp hδ
    have h3 : Real.exp (-θ) * Real.exp (-δ) * Real.exp δ = Real.exp (-θ) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    nlinarith [Real.exp_pos (-θ)]
  exact (one_div_le_one_div (by positivity) h1).1 hi

-- The gain in `1/σ` of a step-reward update: `1/q - 1/q' ≥ η(1-q)²/(1+ηq(1-q))`.
private theorem inv_sigmoid_step (θ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    η * (1 - sigmoid θ) ^ 2 / (1 + η * sigmoid θ * (1 - sigmoid θ)) ≤
      1 / sigmoid θ - 1 / sigmoid (θ + η * sigmoid θ * (1 - sigmoid θ)) := by
  set q := sigmoid θ with hq
  have hq0 : 0 < q := sigmoid_pos θ
  have hq1 : q < 1 := sigmoid_lt_one θ
  set δ := η * q * (1 - q) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have he : Real.exp (-θ) = (1 - q) / q := by
    have h := inv_sigmoid θ
    rw [← hq] at h
    field_simp at h ⊢
    linarith
  rw [inv_sigmoid, inv_sigmoid (θ + δ), neg_add, Real.exp_add, he]
  have hexp : Real.exp (-δ) ≤ 1 / (1 + δ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp δ])
  have h1 : (1 - q) / q * (1 - 1 / (1 + δ)) ≤ (1 - q) / q * (1 - Real.exp (-δ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hq0.le)
  have e : (1 - q) / q * (1 - 1 / (1 + δ)) = η * (1 - q) ^ 2 / (1 + δ) := by
    rw [hδ]; field_simp; ring
  rw [e] at h1
  have e2 : 1 + (1 - q) / q - (1 + (1 - q) / q * Real.exp (-δ)) =
      (1 - q) / q * (1 - Real.exp (-δ)) := by ring
  rw [e2]
  exact h1

/-- **The outcome gradient of a step is its step gradient damped by the success of the other
steps.** Let $L$ be a number of steps, $\theta \in \mathbb{R}^L$, $q_i = \sigma(\theta_i)$ with
$\sigma(t) = 1/(1 + e^{-t})$, and $P = \prod_i q_i$. For every step $j$:

1. the partial derivative of $P$ in $\theta_j$ is $P (1 - q_j)$;
2. the partial derivative of $\sum_i q_i$ in $\theta_j$ is $q_j (1 - q_j)$;
3. $P (1 - q_j) = \big(\prod_{i \ne j} q_i\big)\, q_j (1 - q_j)$.

Source: derived here. -/
theorem stepRewards_gradients {L : ℕ} (θ : Fin L → ℝ) (j : Fin L) :
    HasDerivAt (fun t ↦ ∏ i, sigmoid (Function.update θ j t i))
      ((∏ i, sigmoid (θ i)) * (1 - sigmoid (θ j))) (θ j) ∧
    HasDerivAt (fun t ↦ ∑ i, sigmoid (Function.update θ j t i))
      (sigmoid (θ j) * (1 - sigmoid (θ j))) (θ j) ∧
    (∏ i, sigmoid (θ i)) * (1 - sigmoid (θ j)) =
      (∏ i ∈ univ.erase j, sigmoid (θ i)) * (sigmoid (θ j) * (1 - sigmoid (θ j))) := by
  set C := ∏ i ∈ univ.erase j, sigmoid (θ i) with hC
  set S := ∑ i ∈ univ.erase j, sigmoid (θ i) with hS
  have hup : ∀ t, ∀ i ∈ univ.erase j, sigmoid (Function.update θ j t i) = sigmoid (θ i) :=
    fun t i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hprod : ∀ t, ∏ i, sigmoid (Function.update θ j t i) = sigmoid t * C := fun t ↦ by
    rw [← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self,
      Finset.prod_congr rfl (hup t)]
  have hsum : ∀ t, ∑ i, sigmoid (Function.update θ j t i) = sigmoid t + S := fun t ↦ by
    rw [← Finset.add_sum_erase univ _ (mem_univ j), Function.update_self,
      Finset.sum_congr rfl (hup t)]
  have hall : ∏ i, sigmoid (θ i) = sigmoid (θ j) * C := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun t ↦ ∏ i, sigmoid (Function.update θ j t i)) = fun t ↦ sigmoid t * C from
      funext hprod, hall]
    convert (hasDerivAt_sigmoid (θ j)).mul_const C using 1
    ring
  · rw [show (fun t ↦ ∑ i, sigmoid (Function.update θ j t i)) = fun t ↦ sigmoid t + S from
      funext hsum]
    exact (hasDerivAt_sigmoid (θ j)).add_const S
  · rw [hall]
    ring

/-- **With a reward for the final answer, exact gradient ascent with step size $\eta \ge 0$ on an
answer of $L$ independent steps needs at least $(1/P_0 - 2)/(\eta L)$ iterations to reach success
probability one half from $P_0$, read as $0$ when $\eta L = 0$.** Let $L$ be the number of steps of
an answer, $\eta \ge 0$ the step size of the gradient, and $\theta_0, \theta_1, \dots$ points of
$\mathbb{R}^L$ obtained by exact gradient ascent on the success probability $P = \prod_i
\sigma(\theta_i)$: $\theta_{n+1, j} = \theta_{n, j} + \eta P_n (1 - \sigma(\theta_{n, j}))$, where
$\sigma(t) = 1/(1 + e^{-t})$ and $P_n = \prod_i \sigma(\theta_{n, i})$. Then:

1. $P_{n+1} \le P_n e^{\eta L P_n}$ for every $n$;
2. $1/P_n \ge 1/P_0 - \eta L n$ for every $n$;
3. every $n$ with $P_n \ge 1/2$ satisfies $n \ge (1/P_0 - 2)/(\eta L)$, with $x/0 = 0$.

Source: derived here. Rewards for the final answer and rewards for each step of an answer are
compared experimentally, on mathematical word problems, by J. Uesato, N. Kushman, R. Kumar, F. Song,
N. Siegel, L. Wang, A. Creswell, G. Irving and I. Higgins, *Solving Math Word Problems with Process-
and Outcome-based Feedback*, 2022 (not read; unverified). -/
theorem outcomeReward_steps_ge {L : ℕ} {η : ℝ} (hη : 0 ≤ η) (θ : ℕ → Fin L → ℝ)
    (hθ : ∀ n j, θ (n + 1) j = θ n j + η * (∏ i, sigmoid (θ n i)) * (1 - sigmoid (θ n j))) :
    let P : ℕ → ℝ := fun n ↦ ∏ i, sigmoid (θ n i)
    (∀ n, P (n + 1) ≤ P n * Real.exp (η * L * P n)) ∧
    (∀ n, 1 / P 0 - η * L * n ≤ 1 / P n) ∧
    ∀ n, 1 / 2 ≤ P n → (1 / P 0 - 2) / (η * L) ≤ n := by
  intro P
  have hP : ∀ n, 0 < P n := fun n ↦ Finset.prod_pos fun i _ ↦ sigmoid_pos _
  -- One step multiplies `P` by at most `e^{η L P}`.
  have hstep : ∀ n, P (n + 1) ≤ P n * Real.exp (η * L * P n) := by
    intro n
    have hδ : ∀ i, 0 ≤ η * P n * (1 - sigmoid (θ n i)) := fun i ↦
      mul_nonneg (mul_nonneg hη (hP n).le) (by linarith [sigmoid_lt_one (θ n i)])
    calc P (n + 1) = ∏ i, sigmoid (θ n i + η * P n * (1 - sigmoid (θ n i))) := by
          simp only [P, hθ]
      _ ≤ ∏ i, (sigmoid (θ n i) * Real.exp (η * P n * (1 - sigmoid (θ n i)))) :=
          Finset.prod_le_prod₀ (fun i _ ↦ (sigmoid_pos _).le)
            fun i _ ↦ sigmoid_add_le _ (hδ i)
      _ = P n * Real.exp (∑ i, η * P n * (1 - sigmoid (θ n i))) := by
          rw [Finset.prod_mul_distrib, Real.exp_sum]
      _ ≤ P n * Real.exp (η * L * P n) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hP n).le
          calc ∑ i, η * P n * (1 - sigmoid (θ n i)) ≤ ∑ _i : Fin L, η * P n :=
                Finset.sum_le_sum fun i _ ↦ by
                  have := sigmoid_pos (θ n i)
                  have : 0 ≤ η * P n := mul_nonneg hη (hP n).le
                  nlinarith
            _ = η * L * P n := by simp; ring
  -- The inverse of `P` decreases by at most `η L` per step.
  have hinv : ∀ n, 1 / P n - η * L ≤ 1 / P (n + 1) := by
    intro n
    have h1 : 1 / (P n * Real.exp (η * L * P n)) ≤ 1 / P (n + 1) :=
      one_div_le_one_div_of_le (hP _) (hstep n)
    have h2 : 1 / (P n * Real.exp (η * L * P n)) = Real.exp (-(η * L * P n)) / P n := by
      rw [Real.exp_neg]; field_simp
    have h3 : (1 - η * L * P n) / P n ≤ Real.exp (-(η * L * P n)) / P n :=
      div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (-(η * L * P n))])
        (hP n).le
    have e : (1 - η * L * P n) / P n = 1 / P n - η * L := by
      have := (hP n).ne'
      rw [sub_div, one_div, mul_div_assoc, div_self this, mul_one]
    linarith
  have hlin : ∀ n, 1 / P 0 - η * L * n ≤ 1 / P n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hinv n
      push_cast
      linarith
  refine ⟨hstep, hlin, fun n hn ↦ ?_⟩
  have h2 : 1 / P n ≤ 2 := by
    rw [div_le_iff₀ (hP n)]; linarith
  have h := hlin n
  have hL : 0 ≤ η * (L : ℝ) := mul_nonneg hη (Nat.cast_nonneg L)
  rcases hL.lt_or_eq with hpos | hzero
  · rw [div_le_iff₀ hpos]; linarith
  · rw [← hzero, div_zero]; exact Nat.cast_nonneg n

/-- **With a reward for each step, exact gradient ascent with step size $\eta \ge 0$ reaches success
probability one half after $n + m$ iterations whenever $n c \ge 1/\sigma(\theta_{0, j})$ for every
step $j$ and $m \eta \ge 8L$, where $c = (\eta/4)/(1 + \eta/4)$.** Let $L$ be the number of steps of
an answer, $\eta \ge 0$ the step size of the gradient, and $\theta_0, \theta_1, \dots$ points of
$\mathbb{R}^L$ obtained by exact gradient ascent on $\sum_i \sigma(\theta_i)$: $\theta_{n+1, j} =
\theta_{n, j} + \eta\, \sigma(\theta_{n, j})(1 - \sigma(\theta_{n, j}))$, where $\sigma(t) = 1/(1 +
e^{-t})$. Let $c = (\eta/4)/(1 + \eta/4)$. Then:

1. $\sigma(\theta_{n, j})$ is nondecreasing in $n$ for every $j$;
2. if $\sigma(\theta_{n, j}) \le 1/2$, then
   $1/\sigma(\theta_{n+1, j}) \le 1/\sigma(\theta_{n, j}) - c$;
3. for every $n$ with $n c \ge 1/\sigma(\theta_{0, j})$ for all $j$: $\sigma(\theta_{n, j}) > 1/2$
   for every $j$, and the product $\prod_j \sigma(\theta_{n, j})$ is at least $2^{-L}$;
4. for every such $n$ and every $m$ with $m \eta \ge 8 L$, the success probability after $n + m$
   iterations is at least one half: $\prod_j \sigma(\theta_{n+m, j}) \ge 1/2$.

Source: derived here. Rewards for the final answer and rewards for each step of an answer are
compared experimentally, on mathematical word problems, by J. Uesato, N. Kushman, R. Kumar, F. Song,
N. Siegel, L. Wang, A. Creswell, G. Irving and I. Higgins, *Solving Math Word Problems with Process-
and Outcome-based Feedback*, 2022 (not read; unverified). -/
theorem stepRewards_steps_le {L : ℕ} {η : ℝ} (hη : 0 ≤ η) (θ : ℕ → Fin L → ℝ)
    (hθ : ∀ n j, θ (n + 1) j = θ n j + η * sigmoid (θ n j) * (1 - sigmoid (θ n j))) :
    let c := η / 4 / (1 + η / 4)
    (∀ n j, sigmoid (θ n j) ≤ sigmoid (θ (n + 1) j)) ∧
    (∀ n j, sigmoid (θ n j) ≤ 1 / 2 → 1 / sigmoid (θ (n + 1) j) ≤ 1 / sigmoid (θ n j) - c) ∧
    (∀ n : ℕ, (∀ j, 1 / sigmoid (θ 0 j) ≤ n * c) →
      (∀ j, 1 / 2 < sigmoid (θ n j)) ∧ (1 / 2) ^ L ≤ ∏ j, sigmoid (θ n j)) ∧
    ∀ n m : ℕ, (∀ j, 1 / sigmoid (θ 0 j) ≤ n * c) → 8 * L ≤ m * η →
      1 / 2 ≤ ∏ j, sigmoid (θ (n + m) j) := by
  intro c
  have hmono : ∀ n j, sigmoid (θ n j) ≤ sigmoid (θ (n + 1) j) := fun n j ↦ by
    rw [hθ]
    refine sigmoid_le (le_add_of_nonneg_right ?_)
    have h0 := sigmoid_pos (θ n j)
    have h1 := sigmoid_lt_one (θ n j)
    exact mul_nonneg (mul_nonneg hη h0.le) (by linarith)
  have hgain : ∀ n j, sigmoid (θ n j) ≤ 1 / 2 →
      1 / sigmoid (θ (n + 1) j) ≤ 1 / sigmoid (θ n j) - c := by
    intro n j hq
    set q := sigmoid (θ n j) with hqd
    have hq0 : 0 < q := sigmoid_pos _
    have h := inv_sigmoid_step (θ n j) hη
    rw [← hqd, ← hθ] at h
    have hq1 : q < 1 := sigmoid_lt_one _
    have hc : c ≤ η * (1 - q) ^ 2 / (1 + η * q * (1 - q)) := by
      have hd : 0 < 1 + η * q * (1 - q) := by
        have : 0 ≤ η * q * (1 - q) := mul_nonneg (mul_nonneg hη hq0.le) (by linarith)
        linarith
      refine div_le_div₀ (by positivity) ?_ hd ?_
      · have : 1 / 4 ≤ (1 - q) ^ 2 := by nlinarith
        nlinarith
      · have : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
        nlinarith
    linarith
  have hhalf : ∀ n : ℕ, (∀ j, 1 / sigmoid (θ 0 j) ≤ n * c) → ∀ j, 1 / 2 < sigmoid (θ n j) := by
    intro n hn j
    by_contra hcon
    push Not at hcon
    have hmon : Monotone fun k ↦ sigmoid (θ k j) := monotone_nat_of_le_succ fun k ↦ hmono k j
    have hle : ∀ k ≤ n, sigmoid (θ k j) ≤ 1 / 2 := fun k hk ↦ (hmon hk).trans hcon
    have hind : ∀ k ≤ n, 1 / sigmoid (θ k j) ≤ 1 / sigmoid (θ 0 j) - k * c := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hgain k j (hle k (by omega))
        push_cast
        linarith
    have h := hind n le_rfl
    have hpos : 0 < 1 / sigmoid (θ n j) := one_div_pos.2 (sigmoid_pos _)
    linarith [hn j]
  refine ⟨hmono, hgain, fun n hn ↦ ⟨hhalf n hn, ?_⟩, fun n m hn hm ↦ ?_⟩
  · calc (1 / 2 : ℝ) ^ L = ∏ _j : Fin L, (1 / 2 : ℝ) := by simp
      _ ≤ ∏ j, sigmoid (θ n j) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ (hhalf n hn j).le
  · -- The odds `e^θ` increase by at least `η / 4` per iteration once they are at least `1`.
    have hodds : ∀ (j : Fin L) (k : ℕ), 1 + k * η / 4 ≤ Real.exp (θ (n + k) j) := by
      intro j k
      induction k with
      | zero =>
        have h := hhalf n hn j
        rw [sigmoid_eq_odds, lt_div_iff₀ (by positivity)] at h
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        linarith
      | succ k ih =>
        have h0 : 0 ≤ (k : ℝ) * η / 4 := by positivity
        rw [← add_assoc, hθ, Real.exp_add]
        set w := Real.exp (θ (n + k) j) with hw
        have hw1 : 1 ≤ w := by linarith
        have hδ : η * sigmoid (θ (n + k) j) * (1 - sigmoid (θ (n + k) j)) =
            η * w / (1 + w) ^ 2 := by
          rw [sigmoid_eq_odds, ← hw]; field_simp; ring
        have h1 : w * (1 + η * w / (1 + w) ^ 2) ≤
            w * Real.exp (η * sigmoid (θ (n + k) j) * (1 - sigmoid (θ (n + k) j))) := by
          rw [hδ]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (η * w / (1 + w) ^ 2)])
            (by linarith)
        have h2 : η / 4 ≤ w * (η * w / (1 + w) ^ 2) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [mul_nonneg hη (by nlinarith : (0 : ℝ) ≤ (2 * w) ^ 2 - (1 + w) ^ 2)]
        push_cast
        linarith
    have hL : (0 : ℝ) < 2 * L + 2 := by positivity
    have hj : ∀ j, 1 + -(1 / (2 * (L : ℝ) + 2)) ≤ sigmoid (θ (n + m) j) := by
      intro j
      have h := hodds j m
      rw [sigmoid_eq_odds]
      set w := Real.exp (θ (n + m) j)
      have hw : 2 * (L : ℝ) + 2 ≤ 1 + w := by linarith
      have h1 := one_div_le_one_div_of_le hL hw
      have h2 : w / (1 + w) = 1 - 1 / (1 + w) := by
        have : 1 + w ≠ 0 := by linarith
        field_simp
        ring
      linarith
    have hb : 1 / (2 * (L : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
    calc (1 / 2 : ℝ) ≤ 1 + L * -(1 / (2 * (L : ℝ) + 2)) := by
          have : (L : ℝ) * (1 / (2 * (L : ℝ) + 2)) ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ hL (by norm_num)]
            linarith
          linarith
      _ ≤ (1 + -(1 / (2 * (L : ℝ) + 2))) ^ L := one_add_mul_le_pow (by linarith) L
      _ = ∏ _j : Fin L, (1 + -(1 / (2 * (L : ℝ) + 2))) := by simp
      _ ≤ ∏ j, sigmoid (θ (n + m) j) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun j _ ↦ hj j

end Cslib.MachineLearning.VerifiableRewards
