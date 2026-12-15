/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Backward equation and first-division identity of the linear birth–death process

For the linear birth–death process with per-capita birth rate `b ≥ 0` and death rate `d ≥ 0` and
for `t ≥ 0`, `MathlibExt.Probability.LinearBirthDeath.prob b d t` is Kendall's law of the
population at time `t` started from one individual, and `transitionProb b d t x` is its `x`-fold
convolution, the law started from `x` individuals. This file proves:

* `transitionProb_eq_coeff_pow`, `transitionProb_add`: `p(x → ·, t)` is the coefficient
  sequence of the `x`-th power of the generating series of Kendall's law, so
  `p(x + y → ·, t)` is the convolution of `p(x → ·, t)` and `p(y → ·, t)`;
* `transitionProb_zero_time`: `p(x → y, 0) = δ_{x y}`;
* `hasDerivAt_prob_backward`: Kendall's law solves the **backward** Kolmogorov equation
  `p₁' = b p₂ - (b + d) p₁ + d δ₀`, where `p₂ = p(2 → ·, t)`;
* `prob_eq_first_division`: its integrated form. For `0 ≤ r₊`, `0 ≤ r₋` and `λ > 0`, with
  `b = r₊ λ` and `d = r₋ λ`,
  `p(1 → k, u) = e^{-λ u} δ_{1 k} + ∫₀ᵘ λ e^{-λ σ} (r₋ δ_{0 k} + (1 - r₊ - r₋) p(1 → k, u - σ)
  + r₊ p(2 → k, u - σ)) dσ`. When `r₊ + r₋ ≤ 1` and `u ≥ 0`, this decomposes the law from one
  individual at its first division, if every individual lives for an exponential time of rate
  `λ` and then leaves `0`, `1` or `2` individuals with probabilities `r₋`, `1 - r₊ - r₋` and `r₊`,
  the lifetimes and the numbers left being independent of each other and across individuals;
* `hasDerivAt_transitionProb_zero_time`: the derivative of `t ↦ p(n → k, t)` at `t = 0` is the
  generator of the process, with birth rate `b n` and death rate `d n`.

## Implementation notes

The backward equation is derived here from the forward equations `hasDerivAt_prob_zero` and
`hasDerivAt_prob_succ` of `MathlibExt.Probability.LinearBirthDeath` and the closed form of
Kendall's law, using `b α(t) = d β(t)` (`mul_extinctionProb_eq_mul_geomRatio`). The
first-division identity is its integrated form, by the variation-of-constants formula for
`p₁' + λ p₁ = λ (r₋ δ₀ + (1 - r₊ - r₋) p₁ + r₊ p₂)`; the generator follows from the forward
equations at `t = 0` and the convolution identity. `MathlibExt.Probability.LinearBirthDeath`
gives the references for Kendall's law.
-/

@[expose] public section

open Real Finset

namespace MathlibExt.Probability.LinearBirthDeath

-- **Transition probabilities as power-series coefficients.** `p(x → k, t)` is the coefficient
-- of `X ^ k` in the `x`-th power of the generating series `∑ₙ prob b d t n Xⁿ` of Kendall's law.
theorem transitionProb_eq_coeff_pow (b d t : ℝ) (x k : ℕ) :
    transitionProb b d t x k = PowerSeries.coeff k (PowerSeries.mk (prob b d t) ^ x) := by
  induction x generalizing k with
  | zero => simp [transitionProb, PowerSeries.coeff_one]
  | succ x ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    simp [transitionProb, ih]

/-- **Branching property of the transition probabilities.** For all real `b`, `d`, `t` and all
naturals `x`, `y`, `k`, the functions `p(x → k, t)` of `transitionProb` satisfy
`p(x + y → k, t) = ∑_{i + j = k} p(x → i, t) p(y → j, t)`. For `b, d, t ≥ 0` they are probability
laws, and the law from `x + y` individuals is the convolution of the laws from `x` and from `y`
individuals.

Source: derived here. -/
theorem transitionProb_add (b d t : ℝ) (x y k : ℕ) :
    transitionProb b d t (x + y) k =
      ∑ ij ∈ antidiagonal k, transitionProb b d t x ij.1 * transitionProb b d t y ij.2 := by
  simp only [transitionProb_eq_coeff_pow, pow_add, PowerSeries.coeff_mul]

-- **Transition probabilities at time zero.** `p(x → y, 0) = 1` if `y = x` and `0` otherwise.
theorem transitionProb_zero_time (b d : ℝ) (x y : ℕ) :
    transitionProb b d 0 x y = if y = x then 1 else 0 := by
  have h : PowerSeries.mk (prob b d 0) = PowerSeries.X := by
    ext n
    simp [prob_zero_time, PowerSeries.coeff_X]
  rw [transitionProb_eq_coeff_pow, h, PowerSeries.coeff_X_pow]

-- **Kendall's two ratios.** `b α(t) = d β(t)`, where `α` is the extinction probability and
-- `β` the geometric ratio of Kendall's law.
theorem mul_extinctionProb_eq_mul_geomRatio (b d t : ℝ) :
    b * extinctionProb b d t = d * geomRatio b d t := by
  unfold extinctionProb geomRatio
  split_ifs with h
  · rw [h]
  · ring

/-- The law from two individuals at `k = 0` is `α(t) ^ 2`. -/
private lemma transitionProb_two_zero (b d t : ℝ) :
    transitionProb b d t 2 0 = extinctionProb b d t ^ 2 :=
  transitionProb_zero_right b d t 2

/-- The law from two individuals is the self-convolution of Kendall's law. -/
private lemma transitionProb_two (b d t : ℝ) (k : ℕ) :
    transitionProb b d t 2 k = ∑ ij ∈ antidiagonal k, prob b d t ij.1 * prob b d t ij.2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, transitionProb_add]
  simp only [transitionProb_one_left]

/-- The self-convolution of Kendall's law at `1`. -/
private lemma transitionProb_two_one (b d t : ℝ) :
    transitionProb b d t 2 1 = 2 * extinctionProb b d t * prob b d t 1 := by
  rw [transitionProb_two, Nat.sum_antidiagonal_succ]
  simp [prob]
  ring

/-- The self-convolution of Kendall's law at `m + 2`:
`2 α p_{m+2} + (m + 1) (1 - α)² (1 - β)² β ^ m`. -/
private lemma transitionProb_two_add_two (b d t : ℝ) (m : ℕ) :
    transitionProb b d t 2 (m + 2) =
      2 * extinctionProb b d t * prob b d t (m + 2) +
        (m + 1) * ((1 - extinctionProb b d t) * (1 - geomRatio b d t)) ^ 2 *
          geomRatio b d t ^ m := by
  rw [transitionProb_two, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
  have hsum : ∑ ij ∈ antidiagonal m, prob b d t (ij.1 + 1) * prob b d t (ij.2 + 1) =
      (m + 1) * ((1 - extinctionProb b d t) * (1 - geomRatio b d t)) ^ 2 *
        geomRatio b d t ^ m := by
    have hterm : ∀ ij ∈ antidiagonal m, prob b d t (ij.1 + 1) * prob b d t (ij.2 + 1) =
        ((1 - extinctionProb b d t) * (1 - geomRatio b d t)) ^ 2 * geomRatio b d t ^ m := by
      intro ij hij
      rw [mem_antidiagonal] at hij
      simp only [prob]
      rw [← hij, pow_add]
      ring
    rw [sum_congr rfl hterm, sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast
    ring
  simp only [prob] at hsum ⊢
  rw [hsum]
  ring

/-- **Backward Kolmogorov equation for Kendall's law.** For `0 ≤ b`, `0 ≤ d`, `0 ≤ t` and every
natural `k`, Kendall's law `p(1 → k, ·)` of the linear birth–death process with birth rate `b` and
death rate `d` has at `t` the derivative
`b p(2 → k, t) - (b + d) p(1 → k, t) + d δ_{0 k}`.

Source: derived here. -/
theorem hasDerivAt_prob_backward {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (k : ℕ) :
    HasDerivAt (fun s ↦ prob b d s k)
      (b * transitionProb b d t 2 k - (b + d) * prob b d t k + if k = 0 then d else 0) t := by
  have key := mul_extinctionProb_eq_mul_geomRatio b d t
  rcases k with _ | n
  · have h := hasDerivAt_extinctionProb hb hd ht
    rw [transitionProb_two_zero]
    simp only [prob, ite_true]
    convert h using 1
    ring
  · have h := hasDerivAt_prob_succ hb hd ht n
    simp only [Nat.succ_ne_zero, ite_false, add_zero]
    convert h using 1
    rcases n with _ | m
    · rw [transitionProb_two_one]
      simp only [prob, Nat.cast_zero, pow_zero, mul_one, pow_one, zero_add]
      linear_combination (2 * (1 - extinctionProb b d t) * (1 - geomRatio b d t)) * key
    · rw [show m + 1 + 1 = m + 2 from rfl, transitionProb_two_add_two]
      simp only [prob]
      push_cast
      ring_nf
      linear_combination
        (-((1 - extinctionProb b d t) * (1 - geomRatio b d t) * geomRatio b d t ^ m *
          (m + 1 - (m + 3) * geomRatio b d t))) * key

/-- Kendall's law is differentiable in time at every `t ≥ 0`. -/
private lemma differentiableAt_prob {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (n : ℕ) :
    DifferentiableAt ℝ (fun s ↦ prob b d s n) t := by
  rcases n with _ | n
  · exact (hasDerivAt_prob_zero hb hd ht).differentiableAt
  · exact (hasDerivAt_prob_succ hb hd ht n).differentiableAt

/-- The law from two individuals is differentiable in time at every `t ≥ 0`. -/
private lemma differentiableAt_transitionProb_two {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (k : ℕ) : DifferentiableAt ℝ (fun s ↦ transitionProb b d s 2 k) t := by
  simp_rw [transitionProb_two]
  exact DifferentiableAt.fun_sum fun ij _ ↦
    (differentiableAt_prob hb hd ht ij.1).mul (differentiableAt_prob hb hd ht ij.2)

-- The transition probabilities are differentiable in time at every `t ≥ 0`.
theorem differentiableAt_transitionProb {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (x k : ℕ) : DifferentiableAt ℝ (fun s ↦ transitionProb b d s x k) t := by
  induction x generalizing k with
  | zero => exact differentiableAt_const _
  | succ x ih =>
    exact DifferentiableAt.fun_sum fun ij _ ↦ (differentiableAt_prob hb hd ht ij.1).mul (ih ij.2)

/-- **First-division identity for Kendall's law.** For `0 ≤ r₊`, `0 ≤ r₋`, `0 < λ`, `0 ≤ u`
and every natural `k`, the transition probabilities of the linear birth–death process with birth
rate `r₊ λ` and death rate `r₋ λ` satisfy
`p(1 → k, u) = e^{-λ u} δ_{1 k} + ∫₀ᵘ λ e^{-λ σ} (r₋ δ_{0 k} + (1 - r₊ - r₋) p(1 → k, u - σ)
+ r₊ p(2 → k, u - σ)) dσ`.
When `r₊ + r₋ ≤ 1`, this is the decomposition at the first division of an individual that lives
for an exponential time of rate `λ` and then leaves `0`, `1` or `2` individuals with
probabilities `r₋`, `1 - r₊ - r₋` and `r₊`, the lifetimes and the numbers left being independent of
each other and across individuals.

Source: derived here. -/
theorem prob_eq_first_division {lam rPlus rMinus u : ℝ} (hPlus : 0 ≤ rPlus)
    (hMinus : 0 ≤ rMinus) (hlam : 0 < lam) (hu : 0 ≤ u) (k : ℕ) :
    prob (rPlus * lam) (rMinus * lam) u k =
      exp (-(lam * u)) * (if k = 1 then 1 else 0) +
        ∫ σ in (0 : ℝ)..u, lam * exp (-(lam * σ)) *
          ((if k = 0 then rMinus else 0) +
            (1 - rPlus - rMinus) * prob (rPlus * lam) (rMinus * lam) (u - σ) k +
            rPlus * transitionProb (rPlus * lam) (rMinus * lam) (u - σ) 2 k) := by
  set b := rPlus * lam
  set d := rMinus * lam
  have hb : 0 ≤ b := mul_nonneg hPlus hlam.le
  have hd : 0 ≤ d := mul_nonneg hMinus hlam.le
  set g : ℝ → ℝ := fun s ↦ (if k = 0 then rMinus else 0) +
    (1 - rPlus - rMinus) * prob b d s k + rPlus * transitionProb b d s 2 k with hg
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun s ↦ exp (lam * s) * prob b d s k)
      (lam * exp (lam * s) * g s) s := by
    intro s hs
    rw [Set.uIcc_of_le hu] at hs
    have he : HasDerivAt (fun s ↦ exp (lam * s)) (exp (lam * s) * lam) s := by
      simpa using ((hasDerivAt_id s).const_mul lam).exp
    convert he.mul (hasDerivAt_prob_backward hb hd hs.1 k) using 1
    simp only [hg, b, d]
    split_ifs <;> ring
  have hcont : ContinuousOn (fun s ↦ lam * exp (lam * s) * g s) (Set.uIcc 0 u) := by
    intro s hs
    rw [Set.uIcc_of_le hu] at hs
    refine ContinuousAt.continuousWithinAt ?_
    have h1 := (differentiableAt_prob hb hd hs.1 k).continuousAt
    have h2 := (differentiableAt_transitionProb_two hb hd hs.1 k).continuousAt
    simp only [hg]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simp only [mul_zero, exp_zero, one_mul, prob_zero_time] at hftc
  have hsub : (∫ σ in (0 : ℝ)..u, lam * exp (-(lam * σ)) * g (u - σ)) =
      ∫ s in (0 : ℝ)..u, exp (-(lam * u)) * (lam * exp (lam * s) * g s) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun s ↦ exp (-(lam * u)) * (lam * exp (lam * s) * g s)) u (a := 0) (b := u)
    simp only [sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [show exp (-(lam * σ)) = exp (-(lam * u)) * exp (lam * (u - σ)) by
      rw [← exp_add]; ring_nf]
    ring
  rw [show (fun σ ↦ lam * exp (-(lam * σ)) * ((if k = 0 then rMinus else 0) +
      (1 - rPlus - rMinus) * prob b d (u - σ) k + rPlus * transitionProb b d (u - σ) 2 k)) =
      fun σ ↦ lam * exp (-(lam * σ)) * g (u - σ) from rfl, hsub,
    intervalIntegral.integral_const_mul, hftc]
  have hE : exp (-(lam * u)) * exp (lam * u) = 1 := by rw [← exp_add]; simp
  linear_combination (-(prob b d u k)) * hE

/-- The derivative of Kendall's law at time `0`: `d` at `0`, `-(b + d)` at `1`, `b` at `2`,
and `0` elsewhere. -/
private lemma hasDerivAt_prob_zero_time {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (i : ℕ) :
    HasDerivAt (fun s ↦ prob b d s i)
      (if i = 0 then d else if i = 1 then -(b + d) else if i = 2 then b else 0) 0 := by
  rcases i with _ | _ | _ | i
  · simpa [prob_zero_time] using hasDerivAt_prob_zero hb hd le_rfl
  · simpa [prob_zero_time] using hasDerivAt_prob_succ hb hd le_rfl 0
  · simpa [prob_zero_time] using hasDerivAt_prob_succ hb hd le_rfl 1
  · convert hasDerivAt_prob_succ hb hd le_rfl (i + 2) using 1
    simp [prob_zero_time]

/-- The generator entries of the linear birth–death process, as a function of the current size
`n` and the next size `k`. -/
private lemma generator_succ (b d : ℝ) (n k : ℕ) :
    ((if n ≤ k then (if k - n = 0 then d else if k - n = 1 then -(b + d) else if k - n = 2 then b
      else 0) else 0) +
      if 1 ≤ k then (if k - 1 = n + 1 then b * n else if n = k - 1 + 1 then d * n
        else if k - 1 = n then -((b + d) * n) else 0) else 0) =
      if k = n + 1 + 1 then b * ↑(n + 1) else if n + 1 = k + 1 then d * ↑(n + 1)
        else if k = n + 1 then -((b + d) * ↑(n + 1)) else 0 := by
  split_ifs <;> first
    | (exfalso; omega)
    | (push_cast; ring1)
    | (obtain rfl : n = 0 := (by omega); simp)

/-- **The generator of the linear birth–death process.** For `0 ≤ b`, `0 ≤ d` and all naturals
`n`, `k`, the transition probability `t ↦ p(n → k, t)` of the linear birth–death process with
birth rate `b` and death rate `d` has at `t = 0` the derivative `b n` if `k = n + 1`, else `d n`
if `n = k + 1`, else `-(b + d) n` if `k = n`, and `0` otherwise.

Source: derived here. -/
theorem hasDerivAt_transitionProb_zero_time {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (n k : ℕ) :
    HasDerivAt (fun t ↦ transitionProb b d t n k)
      (if k = n + 1 then b * n else if n = k + 1 then d * n
        else if k = n then -((b + d) * n) else 0) 0 := by
  induction n generalizing k with
  | zero =>
    have h : (fun t ↦ transitionProb b d t 0 k) = fun _ ↦ if k = 0 then (1 : ℝ) else 0 := by
      funext t
      simp [transitionProb]
    rw [h]
    simpa using hasDerivAt_const (0 : ℝ) (if k = 0 then (1 : ℝ) else 0)
  | succ n ih =>
    have hfun : (fun t ↦ transitionProb b d t (n + 1) k) =
        fun t ↦ ∑ ij ∈ antidiagonal k, prob b d t ij.1 * transitionProb b d t n ij.2 := by
      funext t
      rfl
    rw [hfun]
    have hsum := HasDerivAt.fun_sum (u := antidiagonal k) fun ij _ ↦
      (hasDerivAt_prob_zero_time hb hd ij.1).mul (ih ij.2)
    convert hsum using 1
    rw [sum_add_distrib]
    have e1 : ∀ ij ∈ antidiagonal k,
        (if ij.1 = 0 then d else if ij.1 = 1 then -(b + d) else if ij.1 = 2 then b else 0) *
          transitionProb b d 0 n ij.2 =
        if ij.2 = n then
          (if ij.1 = 0 then d else if ij.1 = 1 then -(b + d) else if ij.1 = 2 then b else 0)
        else 0 := by
      intro ij _
      rw [transitionProb_zero_time]
      split_ifs <;> simp
    have e2 : ∀ ij ∈ antidiagonal k, prob b d 0 ij.1 *
        (if ij.2 = n + 1 then b * n else if n = ij.2 + 1 then d * n
          else if ij.2 = n then -((b + d) * n) else 0) =
        if ij.1 = 1 then
          (if ij.2 = n + 1 then b * n else if n = ij.2 + 1 then d * n
            else if ij.2 = n then -((b + d) * n) else 0) else 0 := by
      intro ij _
      rw [prob_zero_time]
      split_ifs <;> simp
    rw [sum_congr rfl e1, sum_congr rfl e2]
    have hS1 : (∑ ij ∈ antidiagonal k, if ij.2 = n then
        (if ij.1 = 0 then d else if ij.1 = 1 then -(b + d) else if ij.1 = 2 then b else 0)
        else 0) = if n ≤ k then (if k - n = 0 then d else if k - n = 1 then -(b + d)
          else if k - n = 2 then b else 0) else 0 := by
      by_cases hnk : n ≤ k
      · rw [ite_eq_left hnk, sum_eq_single (k - n, n)]
        · simp
        · rintro ⟨i, j⟩ hij hne
          rw [mem_antidiagonal] at hij
          have : j ≠ n := by
            rintro rfl
            exact hne (Prod.ext (by simp; omega) rfl)
          simp [this]
        · intro h
          exact absurd (mem_antidiagonal.2 (by simp; omega)) h
      · rw [ite_eq_right hnk]
        refine sum_eq_zero fun ij hij ↦ ?_
        rw [mem_antidiagonal] at hij
        have : ij.2 ≠ n := by omega
        simp [this]
    have hS2 : (∑ ij ∈ antidiagonal k, if ij.1 = 1 then
        (if ij.2 = n + 1 then b * n else if n = ij.2 + 1 then d * n
          else if ij.2 = n then -((b + d) * n) else 0) else 0) =
        if 1 ≤ k then (if k - 1 = n + 1 then b * n else if n = k - 1 + 1 then d * n
          else if k - 1 = n then -((b + d) * n) else 0) else 0 := by
      by_cases hk : 1 ≤ k
      · rw [ite_eq_left hk, sum_eq_single (1, k - 1)]
        · simp
        · rintro ⟨i, j⟩ hij hne
          rw [mem_antidiagonal] at hij
          have : i ≠ 1 := by
            rintro rfl
            exact hne (Prod.ext rfl (by simp; omega))
          simp [this]
        · intro h
          exact absurd (mem_antidiagonal.2 (by simp; omega)) h
      · rw [ite_eq_right hk]
        refine sum_eq_zero fun ij hij ↦ ?_
        rw [mem_antidiagonal] at hij
        have : ij.1 ≠ 1 := by omega
        simp [this]
    rw [hS1, hS2]
    exact (generator_succ b d n k).symm

end MathlibExt.Probability.LinearBirthDeath
