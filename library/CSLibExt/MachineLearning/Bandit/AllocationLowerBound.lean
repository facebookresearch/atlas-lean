/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPosterior
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Worst-case regret of adaptive allocation between two Bernoulli arms: a lower bound

A policy pulls one of two arms in each of $n$ rounds, adaptively, and then estimates the means of
both arms from the history. The loss is the largest of the two mean squared errors, and the regret
is the excess of the loss over $\Sigma/n$, where $\Sigma$ is the sum of the variances. This is a
continuous-allocation oracle benchmark; for positive variances it equals the largest empirical-mean
error under fixed proportional allocations when those counts are positive integers. In the worst
case over pairs of Bernoulli arms, every policy and every estimates have regret at least
$n^{-3/2}/400$ for $n \ge 1600$.

## Main statements

* `exists_le_estimation_regret`: for every policy on two arms and all estimates that are
  functions of the history, some pair of Bernoulli arms, the second of mean $0$ or
  $1/(2\lceil\sqrt n/8\rceil)$, gives regret at least $n^{-3/2}/400$.

## Proof

When the second arm is constant $0$, the mean squared error on the first arm, averaged over a
uniform mean $p$ of the first arm, is at least the averaged posterior variance
$p(1 - p)/(T + 2)$, where $T$ is the number of pulls of the first arm. Small regret therefore
forces few pulls of the second arm for some $p$. With few pulls, a second arm of small mean $q$
shows only zeros with probability at least $1/4$, and the estimate of its mean cannot tell $q$
from $0$.

## References

* A. Carpentier, A. Lazaric, M. Ghavamzadeh, R. Munos, P. Auer and A. Antos, *Upper-Confidence-Bound
  Algorithms for Active Learning in Multi-Armed Bandits*, arXiv:1507.04523, 2015, Sections 1 to 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Cslib.MachineLearning.Bandit

/-! ### A Beta integral -/

-- The posterior variance of a Bernoulli parameter under a uniform prior: for `s ≤ T` and every
-- real `e`, `∫ p^s (1 - p)^(T - s) (e - p)² ≥ ∫ p^s (1 - p)^(T - s) p (1 - p) / (T + 2)`.
private theorem integral_mul_sq_ge (s f : ℕ) (e : ℝ) :
    ∫ p in (0 : ℝ)..1, p ^ s * (1 - p) ^ f * p * (1 - p) / (s + f + 2) ≤
      ∫ p in (0 : ℝ)..1, p ^ s * (1 - p) ^ f * (e - p) ^ 2 := by
  set m : ℝ := (s + 1) / (s + f + 2) with hm
  have hT : (0 : ℝ) < s + f + 2 := by positivity
  -- `F = p^(s+1) (1-p)^(f+1)` and its derivative
  set F : ℝ → ℝ := fun p ↦ p ^ (s + 1) * (1 - p) ^ (f + 1) with hF
  have hFd : ∀ p, HasDerivAt F (p ^ s * (1 - p) ^ f * ((s + 1) - (s + f + 2) * p)) p := by
    intro p
    have h1 := (hasDerivAt_pow (s + 1) p).mul (((hasDerivAt_id' p).const_sub 1).pow (f + 1))
    refine h1.congr_deriv ?_
    simp only [add_tsub_cancel_right, Pi.pow_apply]
    push_cast
    ring
  set H : ℝ → ℝ := fun p ↦ (2 * (e - m) * F p - F p * (p - m)) / (s + f + 2) with hH
  set g : ℝ → ℝ := fun p ↦ p ^ s * (1 - p) ^ f * (e - p) ^ 2 -
    p ^ s * (1 - p) ^ f * p * (1 - p) / (s + f + 2) - (e - m) ^ 2 * (p ^ s * (1 - p) ^ f) with hg
  have hHd : ∀ p, HasDerivAt H (g p) p := by
    intro p
    have h1 := (((hFd p).const_mul (2 * (e - m))).sub
      ((hFd p).mul ((hasDerivAt_id' p).sub_const m))).div_const (s + f + 2)
    refine h1.congr_deriv ?_
    simp only [hg, hF]
    rw [hm]
    field_simp
    ring
  have hcont : Continuous g := by
    simp only [hg]
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun p _ ↦ hHd p) (hcont.intervalIntegrable _ _)
  have hH0 : H 0 = 0 := by simp [hH, hF]
  have hH1 : H 1 = 0 := by simp [hH, hF]
  rw [hH0, hH1, sub_zero] at hint
  have hw : 0 ≤ ∫ p in (0 : ℝ)..1, (e - m) ^ 2 * (p ^ s * (1 - p) ^ f) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun p hp ↦ ?_
    have := hp.2
    have : 0 ≤ 1 - p := by linarith
    have := hp.1
    positivity
  have hc1 : Continuous fun p : ℝ ↦ p ^ s * (1 - p) ^ f * (e - p) ^ 2 := by fun_prop
  have hc2 : Continuous fun p : ℝ ↦ p ^ s * (1 - p) ^ f * p * (1 - p) / (s + f + 2) := by
    fun_prop
  have hc3 : Continuous fun p : ℝ ↦ (e - m) ^ 2 * (p ^ s * (1 - p) ^ f) := by fun_prop
  simp only [hg] at hint
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] at hint
  · linarith
  all_goals first
    | exact (hc1.sub hc2).intervalIntegrable _ _
    | exact hc1.intervalIntegrable _ _
    | exact hc2.intervalIntegrable _ _
    | exact hc3.intervalIntegrable _ _

-- `∫₀¹ p (1 - p) dp = 1/6`.
private theorem integral_mul_one_sub : ∫ p in (0 : ℝ)..1, p * (1 - p) = 1 / 6 := by
  have e : (fun p : ℝ ↦ p * (1 - p)) = fun p ↦ p ^ 1 - p ^ 2 := by
    funext p
    ring
  rw [e, intervalIntegral.integral_sub ((continuous_pow 1).intervalIntegrable _ _)
    ((continuous_pow 2).intervalIntegrable _ _), integral_pow, integral_pow]
  norm_num

-- `1 / (T + 2) ≥ N / (n + 2)² + 1 / (n + 2)` when `T + N = n`, `T, N ≥ 0`.
private theorem le_one_div_add_two {T N n : ℝ} (hT : 0 ≤ T) (hN : 0 ≤ N) (hn : T + N = n) :
    N / (n + 2) ^ 2 + 1 / (n + 2) ≤ 1 / (T + 2) := by
  rw [← hn]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_nonneg hN hN, mul_nonneg hN hT, mul_nonneg (mul_nonneg hN hT) hT,
    mul_nonneg (mul_nonneg hN hN) hT, mul_nonneg (mul_nonneg hN hN) hN]

/-! ### The lower bound in a finite model -/

section Finite

variable {H : Type*} (s₀ f₀ s₁ f₁ : H → ℕ)

-- The probability factor `p^(s₀ h) (1 - p)^(f₀ h) q^(s₁ h) (1 - q)^(f₁ h)` of a history `h` with
-- `s₀ h` successes and `f₀ h` failures of the first arm, `s₁ h` and `f₁ h` of the second.
private noncomputable def lik (p q : ℝ) (h : H) : ℝ :=
  p ^ s₀ h * (1 - p) ^ f₀ h * q ^ s₁ h * (1 - q) ^ f₁ h

-- The probability factor is nonnegative for parameters in `[0, 1]`.
private theorem lik_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : H) : 0 ≤ lik s₀ f₀ s₁ f₁ p q h := by
  have : 0 ≤ 1 - p := by linarith
  have : 0 ≤ 1 - q := by linarith
  unfold lik
  positivity

-- The probability factor is continuous in the first parameter.
private theorem continuous_lik (q : ℝ) (h : H) : Continuous fun p ↦ lik s₀ f₀ s₁ f₁ p q h := by
  unfold lik
  fun_prop

-- Steps 1 and 2: if the first arm is estimated with regret at most `c` for every `p` when the
-- second arm is constant `0`, then for some `p` the expected number of pulls of the second arm is
-- at most `6 (n + 2)² (1 / (6 n) + c - 1 / (6 (n + 2)))`.
private theorem exists_expected_pulls_le [Fintype H] {n : ℕ} (hn : 0 < n) (C : H → ℝ)
    (hC : ∀ h, 0 ≤ C h)
    (hsum : ∀ h, s₀ h + f₀ h + (s₁ h + f₁ h) = n)
    (hmass : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∑ h, C h * lik s₀ f₀ s₁ f₁ p 0 h = 1)
    (e₀ : H → ℝ) (c : ℝ)
    (hloss : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ∑ h, C h * lik s₀ f₀ s₁ f₁ p 0 h * (e₀ h - p) ^ 2 ≤ p * (1 - p) / n + c) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, ∑ h, C h * lik s₀ f₀ s₁ f₁ p 0 h * ((s₁ h + f₁ h : ℕ) : ℝ) ≤
      6 * ((n + 2) ^ 2 * (1 / 6 / n + c - 1 / (n + 2) * (1 / 6))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set L := lik s₀ f₀ s₁ f₁ with hL
  set N : H → ℝ := fun h ↦ (s₁ h + f₁ h : ℕ) with hN
  set EN : ℝ → ℝ := fun p ↦ ∑ h, C h * L p 0 h * N h with hEN
  set loss0 : ℝ → ℝ := fun p ↦ ∑ h, C h * L p 0 h * (e₀ h - p) ^ 2 with hloss0
  set B : ℝ → ℝ := fun p ↦ ∑ h, C h * L p 0 h * (p * (1 - p) / (s₀ h + f₀ h + 2)) with hB
  have hcl : ∀ h, Continuous fun p ↦ L p 0 h := fun h ↦ continuous_lik s₀ f₀ s₁ f₁ 0 h
  have hcl' : ∀ h (g : ℝ → ℝ), Continuous g → Continuous fun p ↦ C h * L p 0 h * g p :=
    fun h g hg ↦ (continuous_const.mul (hcl h)).mul hg
  have hcontEN : Continuous EN := continuous_finsetSum _ fun h _ ↦ hcl' h _ continuous_const
  have hcontl : Continuous loss0 := continuous_finsetSum _ fun h _ ↦ hcl' h _ (by fun_prop)
  have hcontB : Continuous B := continuous_finsetSum _ fun h _ ↦ hcl' h _ (by fun_prop)
  -- Step 1: the Bayes bound
  have hbeta : ∫ p in (0 : ℝ)..1, B p ≤ ∫ p in (0 : ℝ)..1, loss0 p := by
    simp only [hB, hloss0]
    rw [intervalIntegral.integral_finsetSum fun h _ ↦ Continuous.intervalIntegrable
      (hcl' h _ (by fun_prop)) _ _, intervalIntegral.integral_finsetSum fun h _ ↦
      Continuous.intervalIntegrable (hcl' h _ (by fun_prop)) _ _]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    have e1 : ∀ p : ℝ, C h * L p 0 h * (p * (1 - p) / (s₀ h + f₀ h + 2)) =
        (C h * 0 ^ s₁ h) * (p ^ s₀ h * (1 - p) ^ f₀ h * p * (1 - p) / (s₀ h + f₀ h + 2)) := by
      intro p
      simp only [hL, lik, sub_zero, one_pow, mul_one]
      ring
    have e2 : ∀ p : ℝ, C h * L p 0 h * (e₀ h - p) ^ 2 =
        (C h * 0 ^ s₁ h) * (p ^ s₀ h * (1 - p) ^ f₀ h * (e₀ h - p) ^ 2) := by
      intro p
      simp only [hL, lik, sub_zero, one_pow, mul_one]
      ring
    simp only [e1, e2, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_mul_sq_ge (s₀ h) (f₀ h) (e₀ h))
      (mul_nonneg (hC h) (pow_nonneg le_rfl _))
  have hB_ge : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      p * (1 - p) * (EN p / (n + 2) ^ 2 + 1 / (n + 2)) ≤ B p := by
    intro p hp
    have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (by linarith [hp.2])
    have e : p * (1 - p) * (EN p / (n + 2) ^ 2 + 1 / (n + 2)) =
        ∑ h, C h * L p 0 h * (p * (1 - p) * (N h / (n + 2) ^ 2 + 1 / (n + 2))) := by
      have hm := hmass p hp.1 hp.2
      have e' : ∑ h, C h * L p 0 h * (p * (1 - p) * (N h / (n + 2) ^ 2 + 1 / (n + 2))) =
          p * (1 - p) / (n + 2) ^ 2 * ∑ h, C h * L p 0 h * N h +
            p * (1 - p) / (n + 2) * ∑ h, C h * L p 0 h := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        field_simp
      rw [e', hm]
      simp only [hEN]
      field_simp
    rw [e]
    refine Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (hC h) (lik_nonneg s₀ f₀ s₁ f₁ hp.1 hp.2 le_rfl zero_le_one h))
    rw [div_eq_mul_one_div (p * (1 - p))]
    refine mul_le_mul_of_nonneg_left (le_one_div_add_two (by positivity) (by positivity) ?_) hpp
    have := hsum h
    simp only [hN]
    push_cast
    exact_mod_cast this
  -- integrating over `p`
  have hint1 : ∫ p in (0 : ℝ)..1, p * (1 - p) * (EN p / (n + 2) ^ 2 + 1 / (n + 2)) ≤
      ∫ p in (0 : ℝ)..1, B p :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hcontB.intervalIntegrable _ _) hB_ge
  have hint2 : ∫ p in (0 : ℝ)..1, loss0 p ≤ ∫ p in (0 : ℝ)..1, (p * (1 - p) / n + c) :=
    intervalIntegral.integral_mono_on zero_le_one (hcontl.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hloss
  set IG := ∫ p in (0 : ℝ)..1, p * (1 - p) * EN p with hIG
  have hcG : Continuous fun p ↦ p * (1 - p) * EN p := by fun_prop
  have e3 : ∫ p in (0 : ℝ)..1, p * (1 - p) * (EN p / (n + 2) ^ 2 + 1 / (n + 2)) =
      IG / (n + 2) ^ 2 + 1 / (n + 2) * (1 / 6) := by
    have : (fun p ↦ p * (1 - p) * (EN p / (n + 2) ^ 2 + 1 / (n + 2))) =
        fun p ↦ p * (1 - p) * EN p / (n + 2) ^ 2 + 1 / (n + 2) * (p * (1 - p)) := by
      funext p
      ring
    rw [this, intervalIntegral.integral_add ((hcG.div_const _).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, integral_mul_one_sub]
  have e4 : ∫ p in (0 : ℝ)..1, (p * (1 - p) / n + c) = 1 / 6 / n + c := by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, intervalIntegral.integral_div, integral_mul_one_sub,
      intervalIntegral.integral_const]
    simp
  set K := (n + 2) ^ 2 * (1 / 6 / n + c - 1 / (n + 2) * (1 / 6)) with hK
  have hIGK : IG ≤ K := by
    have h := hint1.trans (hbeta.trans hint2)
    rw [e3, e4] at h
    have : IG / (n + 2) ^ 2 ≤ 1 / 6 / n + c - 1 / (n + 2) * (1 / 6) := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    rw [hK]
    linarith
  -- Step 2: a parameter with few expected pulls of the second arm
  by_contra hne
  push Not at hne
  have hpos : 0 < ∫ p in (0 : ℝ)..1, p * (1 - p) * (EN p - 6 * K) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun p hp ↦ ?_) zero_lt_one
    have h1 := hne p ⟨hp.1.le, hp.2.le⟩
    have : 0 < p * (1 - p) := mul_pos hp.1 (by linarith [hp.2])
    exact mul_pos this (by simp only [hEN]; linarith)
  have e5 : ∫ p in (0 : ℝ)..1, p * (1 - p) * (EN p - 6 * K) = IG - K := by
    have : (fun p ↦ p * (1 - p) * (EN p - 6 * K)) =
        fun p ↦ p * (1 - p) * EN p - 6 * K * (p * (1 - p)) := by
      funext p
      ring
    rw [this, intervalIntegral.integral_sub (hcG.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      integral_mul_one_sub]
    ring
  linarith

-- Step 3: if at most `M` pulls of the second arm happen with probability at least `1/2` when it
-- is constant `0`, then for `q = 1/(2M)` the losses on the second arm in the two problems
-- `(p, 0)` and `(p, q)` add up to at least `q² / 8`.
private theorem le_loss_add_loss [Fintype H] (C : H → ℝ) (hC : ∀ h, 0 ≤ C h) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hmass : ∑ h, C h * lik s₀ f₀ s₁ f₁ p 0 h = 1) {M : ℕ} (hM : 0 < M)
    (hEN : ∑ h, C h * lik s₀ f₀ s₁ f₁ p 0 h * ((s₁ h + f₁ h : ℕ) : ℝ) ≤ ((M : ℝ) + 1) / 2)
    (e₁ : H → ℝ) :
    (1 / (2 * (M : ℝ))) ^ 2 / 8 ≤ ∑ h, C h * lik s₀ f₀ s₁ f₁ p 0 h * (e₁ h - 0) ^ 2 +
      ∑ h, C h * lik s₀ f₀ s₁ f₁ p (1 / (2 * (M : ℝ))) h * (e₁ h - 1 / (2 * (M : ℝ))) ^ 2 := by
  classical
  set L := lik s₀ f₀ s₁ f₁ with hL
  set N : H → ℝ := fun h ↦ (s₁ h + f₁ h : ℕ) with hN
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set q : ℝ := 1 / (2 * M) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_iff₀ (by positivity)]
    linarith
  have hqM : (M : ℝ) * q = 1 / 2 := by
    rw [hq]
    field_simp
  have hCL : ∀ h, 0 ≤ C h * L p 0 h := fun h ↦
    mul_nonneg (hC h) (lik_nonneg s₀ f₀ s₁ f₁ hp0 hp1 le_rfl zero_le_one h)
  -- Markov
  set Pg := ∑ h, if N h ≤ M then C h * L p 0 h else 0 with hPgdef
  have hPg : 1 / 2 ≤ Pg := by
    have hle : ∑ h, (C h * L p 0 h - if N h ≤ M then C h * L p 0 h else 0) ≤
        ∑ h, C h * L p 0 h * N h / (M + 1) := by
      refine Finset.sum_le_sum fun h _ ↦ ?_
      have hNn : 0 ≤ N h := by simp only [hN]; positivity
      split_ifs with hNM
      · rw [sub_self]
        exact div_nonneg (mul_nonneg (hCL h) hNn) (by positivity)
      · push Not at hNM
        have hN1 : (M : ℝ) + 1 ≤ N h := by
          simp only [hN] at hNM ⊢
          have : M < s₁ h + f₁ h := by exact_mod_cast hNM
          exact_mod_cast this
        rw [sub_zero, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hN1 (hCL h)
    rw [Finset.sum_sub_distrib, hmass, ← Finset.sum_div] at hle
    have : (∑ h, C h * L p 0 h * N h) / (M + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hpt : ∀ h, (if N h ≤ M then C h * L p 0 h else 0) * (q ^ 2 / 4) ≤
      C h * L p 0 h * (e₁ h - 0) ^ 2 + C h * L p q h * (e₁ h - q) ^ 2 := by
    intro h
    have hq' : 0 ≤ C h * L p q h * (e₁ h - q) ^ 2 :=
      mul_nonneg (mul_nonneg (hC h) (lik_nonneg s₀ f₀ s₁ f₁ hp0 hp1 hq0.le hq1 h)) (sq_nonneg _)
    have h0' : 0 ≤ C h * L p 0 h * (e₁ h - 0) ^ 2 := mul_nonneg (hCL h) (sq_nonneg _)
    split_ifs with hNM
    · rcases Nat.eq_zero_or_pos (s₁ h) with hs | hs
      · have hLq : L p q h = L p 0 h * (1 - q) ^ f₁ h := by
          simp only [hL, lik, hs, pow_zero, mul_one, sub_zero, one_pow]
        have hf : (f₁ h : ℝ) ≤ M := by
          simp only [hN, hs, zero_add] at hNM
          exact_mod_cast hNM
        have hfq : (f₁ h : ℝ) * q ≤ 1 / 2 := by
          calc (f₁ h : ℝ) * q ≤ M * q := mul_le_mul_of_nonneg_right hf hq0.le
            _ = 1 / 2 := hqM
        have hb1 : 1 / 2 ≤ (1 - q) ^ f₁ h := by
          have hb := one_add_mul_le_pow (a := -q) (by linarith) (f₁ h)
          have e : (1 : ℝ) + -q = 1 - q := by ring
          rw [e] at hb
          linarith
        have hb2 : (1 - q) ^ f₁ h ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hsq : q ^ 2 / 2 ≤ (e₁ h - 0) ^ 2 + (e₁ h - q) ^ 2 := by
          nlinarith [sq_nonneg (2 * e₁ h - q)]
        rw [hLq]
        set A := C h * L p 0 h with hA
        set u := (1 - q) ^ f₁ h with hu
        set a := (e₁ h - 0) ^ 2 with ha
        set b := (e₁ h - q) ^ 2 with hb
        have hA0 : 0 ≤ A := hCL h
        have ha0 : 0 ≤ a := sq_nonneg _
        have hb0 : 0 ≤ b := sq_nonneg _
        have e : C h * (L p 0 h * u) * b = A * (u * b) := by rw [hA]; ring
        rw [e]
        have h1 : q ^ 2 / 4 ≤ a + u * b := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 hA0]
      · have hL0' : L p 0 h = 0 := by
          simp only [hL, lik, zero_pow hs.ne', mul_zero, zero_mul]
        rw [hL0', mul_zero, zero_mul]
        linarith
    · rw [zero_mul]
      linarith
  calc q ^ 2 / 8 ≤ Pg * (q ^ 2 / 4) := by nlinarith [sq_nonneg q]
    _ = ∑ h, (if N h ≤ M then C h * L p 0 h else 0) * (q ^ 2 / 4) := by
        rw [hPgdef, Finset.sum_mul]
    _ ≤ ∑ h, (C h * L p 0 h * (e₁ h - 0) ^ 2 + C h * L p q h * (e₁ h - q) ^ 2) :=
        Finset.sum_le_sum fun h _ ↦ hpt h
    _ = _ := by rw [Finset.sum_add_distrib]

-- The constants: for `n ≥ 1600`, `x = √n` and `M = ⌈x / 8⌉`, the bound of Steps 1 and 2 on the
-- expected number of pulls is at most `(M + 1) / 2`.
private theorem six_mul_le {n : ℕ} (hn : 1600 ≤ n) :
    6 * (((n : ℝ) + 2) ^ 2 * (1 / 6 / n + 1 / (400 * n * √(n : ℝ)) - 1 / (n + 2) * (1 / 6))) ≤
      ((⌈√(n : ℝ) / 8⌉₊ : ℝ) + 1) / 2 := by
  have hn' : (1600 : ℝ) ≤ n := by exact_mod_cast hn
  set x := √(n : ℝ) with hx
  have hxx : x ^ 2 = n := Real.sq_sqrt (by linarith)
  have hx40 : 40 ≤ x := by
    rw [hx, show (40 : ℝ) = √1600 by
      rw [show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hn'
  have hM1 : x / 8 ≤ ⌈x / 8⌉₊ := Nat.le_ceil _
  have e : 6 * (((n : ℝ) + 2) ^ 2 * (1 / 6 / n + 1 / (400 * n * x) - 1 / (n + 2) * (1 / 6))) =
      (800 * x * (x ^ 2 + 2) + 6 * (x ^ 2 + 2) ^ 2) / (400 * x ^ 3) := by
    rw [← hxx]
    have : 0 < x := by linarith
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : (x / 8 + 1) / 2 ≤ ((⌈x / 8⌉₊ : ℝ) + 1) / 2 := by linarith
  have hd := sub_nonneg.2 hx40
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 400 * x ^ 3),
    mul_nonneg hd hd, mul_nonneg (mul_nonneg hd hd) hd,
    mul_nonneg (mul_nonneg hd hd) (mul_nonneg hd hd)]

-- The constants: for `n ≥ 1600`, `M = ⌈√n / 8⌉` and `q = 1 / (2M)`, the regret allowance of the
-- two problems is at most `q² / 8`.
private theorem add_le_sq_div {n : ℕ} (hn : 1600 ≤ n) :
    (1 / 2 + 1 / (2 * (⌈√(n : ℝ) / 8⌉₊ : ℝ))) / n + 2 * (1 / (400 * n * √(n : ℝ))) ≤
      (1 / (2 * (⌈√(n : ℝ) / 8⌉₊ : ℝ))) ^ 2 / 8 := by
  have hn' : (1600 : ℝ) ≤ n := by exact_mod_cast hn
  set x := √(n : ℝ) with hx
  have hxx : x ^ 2 = n := Real.sq_sqrt (by linarith)
  have hx40 : 40 ≤ x := by
    rw [hx, show (40 : ℝ) = √1600 by
      rw [show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hn'
  set M := ⌈x / 8⌉₊ with hM
  have hM1 : x / 8 ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < x / 8 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hMpos : (0 : ℝ) < M := by linarith
  have hq4 : 1 / (2 * (M : ℝ)) ≤ 4 / x := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h1 : (1 / 2 + 1 / (2 * (M : ℝ))) / n + 2 * (1 / (400 * n * x)) ≤
      (1 / 2 + 4 / x) / n + 2 * (1 / (400 * n * x)) := by
    gcongr
  have e : (1 / 2 + 4 / x) / n + 2 * (1 / (400 * n * x)) = (200 * x + 1602) / (400 * x ^ 3) := by
    rw [← hxx]
    have : 0 < x := by linarith
    field_simp
    ring
  have h2 : (200 * x + 1602) / (400 * x ^ 3) ≤ 2 / (x + 8) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hd := sub_nonneg.2 hx40
    nlinarith [mul_nonneg hd hd, mul_nonneg (mul_nonneg hd hd) hd]
  have h3 : 2 / (x + 8) ^ 2 ≤ (1 / (2 * (M : ℝ))) ^ 2 / 8 := by
    have e' : (1 / (2 * (M : ℝ))) ^ 2 / 8 = 1 / (32 * (M : ℝ) ^ 2) := by
      field_simp
      ring
    rw [e', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

-- The lower bound in the finite model.
private theorem exists_le_loss [Fintype H] {n : ℕ} (hn : 1600 ≤ n) (C : H → ℝ)
    (hC : ∀ h, 0 ≤ C h) (hsum : ∀ h, s₀ h + f₀ h + (s₁ h + f₁ h) = n)
    (hmass : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∑ h, C h * lik s₀ f₀ s₁ f₁ p 0 h = 1)
    (e₀ e₁ : H → ℝ) :
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ (q = 0 ∨ q = 1 / (2 * (⌈√(n : ℝ) / 8⌉₊ : ℝ))) ∧
      (1 / (400 * n * √(n : ℝ)) ≤ ∑ h, C h * lik s₀ f₀ s₁ f₁ p q h * (e₀ h - p) ^ 2 -
          (p * (1 - p) + q * (1 - q)) / n ∨
        1 / (400 * n * √(n : ℝ)) ≤ ∑ h, C h * lik s₀ f₀ s₁ f₁ p q h * (e₁ h - q) ^ 2 -
          (p * (1 - p) + q * (1 - q)) / n) := by
  have hn' : (1600 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM : 0 < ⌈√(n : ℝ) / 8⌉₊ := Nat.ceil_pos.2 (by positivity)
  set M := ⌈√(n : ℝ) / 8⌉₊ with hMdef
  set c := 1 / (400 * (n : ℝ) * √(n : ℝ)) with hc
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hpEN⟩ := exists_expected_pulls_le s₀ f₀ s₁ f₁ (by omega) C hC hsum hmass e₀ c
    fun p hp ↦ by
      have h := (hcon p 0 hp.1 hp.2 (Or.inl rfl)).1
      have : (p * (1 - p) + 0 * (1 - 0)) / n = p * (1 - p) / n := by ring
      linarith
  have hsec := le_loss_add_loss s₀ f₀ s₁ f₁ C hC hp.1 hp.2 (hmass p hp.1 hp.2) hM
    (hpEN.trans (six_mul_le hn)) e₁
  have hA := (hcon p 0 hp.1 hp.2 (Or.inl rfl)).2
  have hB := (hcon p (1 / (2 * (M : ℝ))) hp.1 hp.2 (Or.inr rfl)).2
  have hfin := add_le_sq_div hn
  set q := 1 / (2 * (M : ℝ)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hqq : q * (1 - q) ≤ q := by nlinarith
  have : (p * (1 - p) + 0 * (1 - 0)) / n + (p * (1 - p) + q * (1 - q)) / n ≤ (1 / 2 + q) / n := by
    rw [← add_div, div_le_div_iff_of_pos_right hn0]
    linarith
  linarith

end Finite

/-! ### Histories of Bernoulli arms -/

section Bridge

-- The natural reward `1` or `0` of a Boolean outcome.
private def rew (b : Bool) : ℕ := if b then 1 else 0

-- The history with real rewards of a history of Boolean outcomes.
private noncomputable def emb {t : ℕ} (h : Fin t → Fin 2 × Bool) : History 2 t :=
  fun i ↦ ((h i).1, (rew (h i).2 : ℝ))

-- Different histories of Boolean outcomes give different histories of real rewards.
private theorem emb_injective (t : ℕ) : Function.Injective (emb (t := t)) := by
  intro g h hgh
  funext i
  have h1 := congrFun hgh i
  simp only [emb, Prod.mk.injEq] at h1
  refine Prod.ext h1.1 ?_
  have h2 := h1.2
  cases hg : (g i).2 <;> cases hh : (h i).2 <;> simp_all [rew]

-- Appending a round commutes with passing to real rewards.
private theorem emb_snoc {t : ℕ} (g : Fin t → Fin 2 × Bool) (x : Fin 2 × Bool) :
    emb (Fin.snoc g x : Fin (t + 1) → Fin 2 × Bool) = Fin.snoc (emb g) (x.1, (rew x.2 : ℝ)) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [emb]
  | cast i => simp [emb]

-- The number of rounds of `h` with outcome `v`.
private def cnt {t : ℕ} (v : Fin 2 × Bool) (h : Fin t → Fin 2 × Bool) : ℕ :=
  #{i | h i = v}

-- Appending a round with outcome `x` adds one to the count of `x`.
private theorem cnt_snoc {t : ℕ} (v : Fin 2 × Bool) (g : Fin t → Fin 2 × Bool)
    (x : Fin 2 × Bool) :
    cnt v (Fin.snoc g x : Fin (t + 1) → Fin 2 × Bool) = cnt v g + if x = v then 1 else 0 := by
  simp only [cnt, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

-- The four counts add up to the number of rounds.
private theorem cnt_sum {t : ℕ} (h : Fin t → Fin 2 × Bool) :
    cnt (0, true) h + cnt (0, false) h + (cnt (1, true) h + cnt (1, false) h) = t := by
  induction t with
  | zero => simp [cnt]
  | succ t ih =>
    have ih' := ih (Fin.init h)
    rw [← Fin.snoc_init_self h]
    simp only [cnt_snoc]
    generalize h (Fin.last t) = x
    obtain ⟨a, b⟩ := x
    fin_cases a <;> cases b <;> simp <;> omega

-- The probability of a Boolean outcome under a Bernoulli arm.
private theorem law_atom (θ : Fin 2 → unitInterval) (a : Fin 2) (b : Bool) :
    (bernoulliEnvironment fun j ↦ (θ j : ℝ)).law a {(rew b : ℝ)} =
      ENNReal.ofReal (if b then (θ a : ℝ) else 1 - θ a) := by
  rw [reward_atom, Bayesian.binomialKernel_apply_singleton _ _ (θ a).2.1 (θ a).2.2]
  cases b <;> simp [rew]

-- The probability of a history of Boolean outcomes is a policy factor, free of the parameters,
-- times the probability of its outcomes.
private theorem exists_atom_eq (π : Policy 2) {t : ℕ} (h : Fin t → Fin 2 × Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : Fin 2 → unitInterval,
      (canonicalLaw (bernoulliEnvironment fun j ↦ (θ j : ℝ)) π t).real {emb h} =
        C * lik (cnt (0, true)) (cnt (0, false)) (cnt (1, true)) (cnt (1, false)) (θ 0) (θ 1)
          h := by
  induction t with
  | zero =>
    refine ⟨1, zero_le_one, fun θ ↦ ?_⟩
    rw [measureReal_def, canonicalLaw_zero,
      Measure.dirac_apply_of_mem (Set.mem_singleton_iff.2 (Subsingleton.elim _ _))]
    simp [lik, cnt]
  | succ t ih =>
    obtain ⟨C, hC0, hC⟩ := ih (Fin.init h)
    rw [← Fin.snoc_init_self h]
    generalize Fin.init h = g at hC ⊢
    generalize h (Fin.last t) = x
    obtain ⟨a, b⟩ := x
    refine ⟨C * (π.kernel t (emb g) {a}).toReal, by positivity, fun θ ↦ ?_⟩
    have hθ0 := (θ a).2.1
    have hθ1 := (θ a).2.2
    rw [emb_snoc, measureReal_def, history_atom_snoc, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← measureReal_def, hC θ, law_atom, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]
    simp only [lik, cnt_snoc]
    fin_cases a <;> cases b <;> simp [pow_succ] <;> ring

-- The histories of Boolean outcomes carry the whole probability.
private theorem sum_atom (π : Policy 2) (θ : Fin 2 → unitInterval) (t : ℕ) :
    ∑ h : Fin t → Fin 2 × Bool,
      canonicalLaw (bernoulliEnvironment fun j ↦ (θ j : ℝ)) π t {emb h} = 1 := by
  set ν := bernoulliEnvironment fun j ↦ (θ j : ℝ) with hν
  induction t with
  | zero =>
    rw [Fintype.sum_unique, canonicalLaw_zero,
      Measure.dirac_apply_of_mem (Set.mem_singleton_iff.2 (Subsingleton.elim _ _))]
  | succ t ih =>
    have hlaw : ∀ a, ν.law a {(rew true : ℝ)} + ν.law a {(rew false : ℝ)} = 1 := by
      intro a
      rw [hν, law_atom, law_atom]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (θ a).2.1 (sub_nonneg.2 (θ a).2.2)]
      simp
    have hg : ∀ g : Fin t → Fin 2 × Bool, ∑ x : Fin 2 × Bool,
        canonicalLaw ν π t {emb g} * π.kernel t (emb g) {x.1} * ν.law x.1 {(rew x.2 : ℝ)} =
          canonicalLaw ν π t {emb g} := by
      intro g
      simp only [mul_assoc, ← Finset.mul_sum]
      conv_rhs => rw [← mul_one (canonicalLaw ν π t {emb g})]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← mul_add, hlaw, mul_one]
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← (Fin.snocEquiv fun _ ↦ Fin 2 × Bool).sum_comp]
    simp only [Fin.snocEquiv_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [emb_snoc, history_atom_snoc, hg]
    exact ih

-- Integrals under the canonical law of Bernoulli arms are finite sums over the histories of
-- Boolean outcomes.
private theorem integral_eq_sum (π : Policy 2) (θ : Fin 2 → unitInterval) {t : ℕ}
    (f : History 2 t → ℝ) :
    ∫ y, f y ∂canonicalLaw (bernoulliEnvironment fun j ↦ (θ j : ℝ)) π t =
      ∑ h : Fin t → Fin 2 × Bool,
        (canonicalLaw (bernoulliEnvironment fun j ↦ (θ j : ℝ)) π t).real {emb h} * f (emb h) := by
  classical
  set μ := canonicalLaw (bernoulliEnvironment fun j ↦ (θ j : ℝ)) π t with hμ
  set E : Finset (History 2 t) := Finset.univ.image emb with hE
  have hinj : ∀ g ∈ (Finset.univ : Finset (Fin t → Fin 2 × Bool)), ∀ h ∈ Finset.univ,
      emb g = emb h → g = h := fun g _ h _ hgh ↦ emb_injective t hgh
  have hE1 : μ E = 1 := by
    rw [← sum_measure_singleton, Finset.sum_image hinj]
    exact sum_atom π θ t
  have hae : ∀ᵐ y ∂μ, y ∈ (E : Set (History 2 t)) := by
    rw [ae_iff]
    change μ (E : Set (History 2 t))ᶜ = 0
    rw [measure_compl E.measurableSet (measure_ne_top _ _), hE1, measure_univ, tsub_self]
  calc ∫ y, f y ∂μ = ∫ y in (E : Set (History 2 t)), f y ∂μ := by
        rw [Measure.restrict_eq_self_of_ae_mem hae]
    _ = _ := by
        rw [setIntegral_finset E (IntegrableOn.of_finite E.finite_toSet), Finset.sum_image hinj]
        simp only [smul_eq_mul]

end Bridge

/-- **For $n \ge 1600$ rounds, every adaptive allocation between two Bernoulli arms and all
estimates of their means from the history have regret at least $n^{-3/2}/400$ for some pair of
means.** Two arms pay Bernoulli rewards of means $\mu_1 = p$ and $\mu_2 = q$. In each of $n \ge
1600$ rounds a policy chooses an arm, possibly at random and depending on the arms and rewards so
far, and observes its reward; after the $n$ rounds, estimates $\hat\mu_1$ and $\hat\mu_2$ of the two
means are computed from the history, by any functions of the history. The loss is $\max_k
\mathbb{E}[(\hat\mu_k - \mu_k)^2]$, the expectation being under the law of the history. Let
$\sigma_1^2 = p(1 - p)$, $\sigma_2^2 = q(1 - q)$ and $\Sigma = \sigma_1^2 + \sigma_2^2$. The regret
is the loss minus $\Sigma/n$. The number $\Sigma/n$ is the continuous-allocation oracle benchmark.
If both variances are positive and fixed allocations $T_k=n\sigma_k^2/\Sigma$ are positive integers,
it is the largest mean squared error of the two empirical means. Fractional allocations are only a
benchmark, not literal runs.

For every policy and all estimates there are $p, q \in [0, 1]$, with $q = 0$ or $q = 1/(2M)$ where
$M = \lceil \sqrt n / 8 \rceil$, and an arm $k$ such that
$$\mathbb{E}[(\hat\mu_k - \mu_k)^2] - \frac{p(1 - p) + q(1 - q)}{n}
\ge \frac{1}{400\, n \sqrt n}.$$
So the regret is at least $n^{-3/2}/400$ for some pair of arms. The bound is a worst-case
statement: the pair depends on the policy, and the second arm may be constant; it says nothing
about a fixed pair of arms with positive variances. The empirical means are a special case of
the estimates.

Source: derived here. The loss and the regret are those of A. Carpentier, A. Lazaric, M.
Ghavamzadeh, R. Munos, P. Auer and A. Antos, *Upper-Confidence-Bound Algorithms for Active Learning
in Multi-Armed Bandits*, arXiv:1507.04523, 2015, Sections 1 to 3, whose Section 1 reports a regret
of order $n^{-3/2}$, up to logarithmic factors, for the allocation rule of A. Antos, V. Grover and
Cs. Szepesvári, *Active learning in heteroscedastic noise*, Theoretical Computer Science 411, 2010
(not read; unverified), and conjectures that this rate is optimal. -/
theorem exists_le_estimation_regret {n : ℕ} (hn : 1600 ≤ n) (π : Policy 2)
    (est : History 2 n → Fin 2 → ℝ) :
    ∃ p q : unitInterval, ((q : ℝ) = 0 ∨ (q : ℝ) = 1 / (2 * (⌈√(n : ℝ) / 8⌉₊ : ℝ))) ∧
      ∃ k : Fin 2, 1 / (400 * n * √(n : ℝ)) ≤
        ∫ h, (est h k - (![p, q] k : ℝ)) ^ 2
            ∂canonicalLaw (bernoulliEnvironment fun j ↦ (![p, q] j : ℝ)) π n -
          ((p : ℝ) * (1 - p) + q * (1 - q)) / n := by
  classical
  choose C hC0 hC using fun h : Fin n → Fin 2 × Bool ↦ exists_atom_eq π h
  have hmass : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∑ h, C h *
      lik (cnt (0, true)) (cnt (0, false)) (cnt (1, true)) (cnt (1, false)) p 0 h = 1 := by
    intro p hp0 hp1
    set θ : Fin 2 → unitInterval := ![⟨p, hp0, hp1⟩, 0] with hθ
    have h1 := sum_atom π θ n
    have hr : ∑ h : Fin n → Fin 2 × Bool,
        (canonicalLaw (bernoulliEnvironment fun j ↦ (θ j : ℝ)) π n).real {emb h} = 1 := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, h1, ENNReal.toReal_one]
    rw [← hr]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [hC h θ]
    simp [hθ]
  obtain ⟨p, q, hp0, hp1, hq, hk⟩ := exists_le_loss (cnt (0, true)) (cnt (0, false))
    (cnt (1, true)) (cnt (1, false)) hn C hC0 (fun h ↦ cnt_sum h) hmass
    (fun h ↦ est (emb h) 0) (fun h ↦ est (emb h) 1)
  have hq01 : 0 ≤ q ∧ q ≤ 1 := by
    rcases hq with hq | hq
    · rw [hq]
      exact ⟨le_rfl, zero_le_one⟩
    · have hM : (1 : ℝ) ≤ ⌈√(n : ℝ) / 8⌉₊ := by
        have : 0 < ⌈√(n : ℝ) / 8⌉₊ := Nat.ceil_pos.2 (by positivity)
        exact_mod_cast this
      rw [hq]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      linarith
  refine ⟨⟨p, hp0, hp1⟩, ⟨q, hq01⟩, hq, ?_⟩
  set θ : Fin 2 → unitInterval := ![⟨p, hp0, hp1⟩, ⟨q, hq01⟩] with hθ
  have hint : ∀ k, ∫ h, (est h k - (θ k : ℝ)) ^ 2
      ∂canonicalLaw (bernoulliEnvironment fun j ↦ (θ j : ℝ)) π n =
      ∑ h, C h * lik (cnt (0, true)) (cnt (0, false)) (cnt (1, true)) (cnt (1, false)) p q h *
        (est (emb h) k - θ k) ^ 2 := by
    intro k
    rw [integral_eq_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [hC h θ]
    simp [hθ]
  rcases hk with hk | hk
  · refine ⟨0, ?_⟩
    rw [hint 0]
    simpa [hθ] using hk
  · refine ⟨1, ?_⟩
    rw [hint 1]
    simpa [hθ] using hk

end Cslib.MachineLearning.Bandit
