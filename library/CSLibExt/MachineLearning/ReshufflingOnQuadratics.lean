/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RandomReshuffling
public import CSLibExt.MachineLearning.GeneralizationBounds.SGDStability

import MathlibExt.Probability.PermutationPairQuadrature
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reshuffling against sampling with replacement on quadratics of the same curvature

Is it better to go through the examples in a new random order at each epoch than to draw each
example independently? This module answers the question for $n$ examples
$f_k(w) = \frac h2 (w - c_k)^2$ on the line with the same curvature $h$: both methods have an
exact mean squared error, and which one is smaller depends only on the sign of $1 - \eta h$.

Throughout, $\eta$ is the step, $q = 1 - \eta h$, $\bar c = \frac1n \sum_k c_k$ is the mean of the
centres, $s^2 = \frac1n \sum_k (c_k - \bar c)^2$, $S_1 = \sum_{i<n} q^i$ and
$S_2 = \sum_{i<n} q^{2i}$. A step on example $k$ maps $w$ to $w - \eta h (w - c_k)$.

* `differentiable_components`: for all real $h$ and $c_k$ the example
  $y \mapsto \frac h2 (y_0 - c_k)^2$ on $\mathbb R^1$ is differentiable.
* `replacement_mean_error`: for $n \ge 1$ and all real $h$, $\eta$ and $x_0$, after $N$ steps on
  independent uniformly drawn examples from $x_0$ the mean of $(x_N - \bar c)^2$ is
  $q^{2N} (x_0 - \bar c)^2 + (\eta h)^2 s^2 \sum_{j<N} q^{2j}$.
* `reshuffling_mean_error`: for $n \ge 1$, $\eta > 0$ and all real $h$ and $\xi$, after $T$ epochs
  along independent uniformly drawn orders from $\xi$ the mean of $(z_T - \bar c)^2$ is
  $q^{2nT} (\xi - \bar c)^2 + (\eta h)^2 s^2 \frac{n S_2 - S_1^2}{n - 1} \sum_{j<T} q^{2nj}$,
  where the quotient by $n - 1$ is $0$ when $n = 1$.
* `reshuffling_versus_replacement`: for $n \ge 2$ examples whose centres are not all equal,
  $h \ne 0$, $\eta > 0$ and $T \ge 1$ epochs from the same start, reshuffling has a smaller mean
  squared error than $nT$ steps with replacement exactly when $\eta h < 1$, the same one exactly
  when $\eta h = 1$, and a larger one exactly when $\eta h > 1$.
* `reshuffling_limits`: for $n \ge 1$, $\eta > 0$ and $0 < \eta h < 2$ the two mean squared errors
  tend to $L_R = (\eta h)^2 s^2 \frac{n S_2 - S_1^2}{(n - 1)(1 - q^{2n})}$ and
  $L_W = (\eta h)^2 s^2 / (1 - q^2)$, and for $n \ge 2$, $L_R = \rho(q) L_W$ with
  $\rho(q) = \bigl(n - \frac{(1 + q)(1 - q^n)}{(1 - q)(1 + q^n)}\bigr) / (n - 1)$.
* `reshuffling_small_steps`: for $n \ge 2$, $\rho(1 - \varepsilon) / \varepsilon^2$ tends to
  $n(n + 1)/12$ as $\varepsilon \to 0^+$.

**Reading.** With two examples at $-1$ and $1$, $h = 1$ and one epoch from $0$, reshuffling gives
$1/16$ and two steps with replacement give $5/16$ for $\eta = 1/2$, while for $\eta = 3/2$
reshuffling gives $81/16$ and sampling with replacement $45/16$. For $n \ge 2$, with
$\varepsilon = \eta h$, the factor $\rho(q)$ in $L_R = \rho(q) L_W$, divided by $(\eta h)^2$, tends
to $n(n + 1)/12$ as $\eta h \to 0^+$.

## References

* K. Mishchenko, A. Khaled and P. Richtárik, *Random Reshuffling: Simple Analysis with Vast
  Improvements*, Advances in Neural Information Processing Systems 33 (2020).
* M. Hardt, B. Recht and Y. Singer, *Train faster, generalize better: stability of stochastic
  gradient descent*, ICML 2016.
* I. Safran and O. Shamir, *How good is SGD with random shuffling?*, COLT 2020.
-/

@[expose] public section

namespace Cslib.MachineLearning.ReshufflingOnQuadratics

open Finset Filter Topology MeasureTheory
open CSLibExt.MachineLearning.GeneralizationBounds (sgmIterate sgmOutput indexMeasure)

variable {n : ℕ}

/-! ### Sums of powers

Finite geometric sums and the sign of $S_1^2 - S_2$. -/

-- The sums over `Fin n` of the reversed powers are the sums of the powers.
private lemma sum_pow_rev (q : ℝ) (k : ℕ) :
    ∑ i : Fin n, (q ^ (n - 1 - (i : ℕ))) ^ k = ∑ i ∈ range n, q ^ (k * i) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (q ^ (n - 1 - i)) ^ k) n,
    ← Finset.sum_range_reflect (fun i => q ^ (k * i)) n]
  refine sum_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm]

-- Double sums of squared differences.
private lemma sum_sum_sub_sq (a : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range m, ∑ j ∈ range m, (a i - a j) ^ 2 =
      2 * (m * ∑ i ∈ range m, a i ^ 2 - (∑ i ∈ range m, a i) ^ 2) := by
  have h : ∀ i j, (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * (a i * a j) := fun i j => by ring
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, sq]
  ring

-- Blocks of `m` consecutive powers.
private lemma sum_range_mul_pow (r : ℝ) (m T : ℕ) :
    ∑ j ∈ range (m * T), r ^ j = (∑ i ∈ range m, r ^ i) * ∑ j ∈ range T, (r ^ m) ^ j := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [← pow_mul, sum_mul]
    exact sum_congr rfl fun i _ => by rw [pow_add, mul_comm]

-- For `n ≥ 2`, `(∑ q^i)² - ∑ q^{2i}` has the sign of `q`.
private lemma sq_sum_sub_sum_pos {q : ℝ} (hn : 2 ≤ n) (hq : 0 < q) :
    ∑ i ∈ range n, q ^ (2 * i) < (∑ i ∈ range n, q ^ i) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : ∀ i, q ^ (2 * i) = q ^ i * q ^ i := fun i => by rw [← pow_add]; ring_nf
  simp only [h1, sq, sum_mul_sum]
  refine sum_lt_sum (fun i _ => ?_) ⟨0, by simp, ?_⟩
  · exact single_le_sum (f := fun j => q ^ i * q ^ j) (fun j _ => by positivity)
      (mem_range.2 (mem_range.1 ‹_›))
  · rw [sum_range_succ' _ (k + 1), sum_range_succ' _ k]
    have : 0 < q ^ 0 * q ^ (0 + 1) := by positivity
    have hs : 0 ≤ ∑ j ∈ range k, q ^ 0 * q ^ (j + 1 + 1) := sum_nonneg fun j _ => by positivity
    linarith

private lemma sq_sum_eq_sum_zero (hn : 1 ≤ n) :
    ∑ i ∈ range n, (0 : ℝ) ^ (2 * i) = (∑ i ∈ range n, (0 : ℝ) ^ i) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [sum_range_succ', zero_pow]

-- `(1 + q) (1 - q)² ((∑ q^i)² - ∑ q^{2i}) = 2 q (1 - q^n) (1 - q^{n-1})`.
private lemma sq_sum_sub_sum_identity (q : ℝ) (m : ℕ) :
    (1 + q) * (1 - q) ^ 2 *
        ((∑ i ∈ range (m + 1), q ^ i) ^ 2 - ∑ i ∈ range (m + 1), q ^ (2 * i)) =
      2 * q * (1 - q ^ (m + 1)) * (1 - q ^ m) := by
  have h1 := geom_sum_mul q (m + 1)
  have h2 := geom_sum_mul (q ^ 2) (m + 1)
  simp only [← pow_mul] at h2
  set S := ∑ i ∈ range (m + 1), q ^ i
  set R := ∑ i ∈ range (m + 1), q ^ (2 * i)
  have hS : S * (1 - q) = 1 - q ^ (m + 1) := by linarith
  have hR : R * (1 - q ^ 2) = 1 - q ^ (2 * (m + 1)) := by linarith
  have e : (1 + q) * (1 - q) ^ 2 * (S ^ 2 - R) =
      (1 + q) * (S * (1 - q)) ^ 2 - (1 - q) * (R * (1 - q ^ 2)) := by ring
  rw [e, hS, hR]
  ring

private lemma sq_sum_sub_sum_neg {q : ℝ} (hn : 2 ≤ n) (hq : q < 0) :
    (∑ i ∈ range n, q ^ i) ^ 2 < ∑ i ∈ range n, q ^ (2 * i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have key := sq_sum_sub_sum_identity q m
  set D := (∑ i ∈ range (m + 1), q ^ i) ^ 2 - ∑ i ∈ range (m + 1), q ^ (2 * i)
  suffices D < 0 by linarith
  have hq1 : (0 : ℝ) < (1 - q) ^ 2 := by nlinarith
  rcases lt_trichotomy q (-1) with hlt | heq | hgt
  · -- for `q < -1` exactly one of `1 - q^(m+1)` and `1 - q^m` is negative
    have hprod : (1 - q ^ (m + 1)) * (1 - q ^ m) < 0 := by
      have hq' : 1 < -q := by linarith
      rcases Nat.even_or_odd m with he | ho
      · have h1 : q ^ m = (-q) ^ m := he.neg_pow q ▸ rfl
        have h2 : 1 < (-q) ^ m := one_lt_pow₀ hq' (by omega)
        have h3 : q ^ (m + 1) < 0 := (he.add_one).pow_neg hq
        rw [h1]
        nlinarith
      · have h1 : q ^ (m + 1) = (-q) ^ (m + 1) := (ho.add_one).neg_pow q ▸ rfl
        have h2 : 1 < (-q) ^ (m + 1) := one_lt_pow₀ hq' (by omega)
        have h3 : q ^ m < 0 := ho.pow_neg hq
        rw [h1]
        nlinarith
    have : 0 < (1 + q) * (1 - q) ^ 2 * D := by rw [key]; nlinarith
    have h1q : 1 + q < 0 := by linarith
    by_contra hD
    push Not at hD
    have : (1 + q) * (1 - q) ^ 2 * D ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1q.le hq1.le) hD
    linarith
  · -- for `q = -1` the first sum is `0` or `1` and the second is `n ≥ 2`
    subst heq
    have h1 := geom_sum_mul (-1 : ℝ) (m + 1)
    have hS : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i = (1 - (-1) ^ (m + 1)) / 2 := by
      linarith
    have hR : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (2 * i) = m + 1 := by
      simp [pow_mul]
    change (∑ i ∈ range (m + 1), (-1 : ℝ) ^ i) ^ 2 - ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (2 * i) < 0
    rw [hS, hR]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rcases neg_one_pow_eq_or ℝ (m + 1) with h | h <;> rw [h] <;> nlinarith
  · -- for `-1 < q < 0` both factors are positive
    have ha : q ^ (m + 1) < 1 := by
      have : |q ^ (m + 1)| < 1 := by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) (by rw [abs_lt]; constructor <;> linarith)
          (by omega)
      exact (abs_lt.1 this).2
    have hb : q ^ m < 1 := by
      have : |q ^ m| < 1 := by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) (by rw [abs_lt]; constructor <;> linarith)
          (by omega)
      exact (abs_lt.1 this).2
    have : (1 + q) * (1 - q) ^ 2 * D < 0 := by
      rw [key]
      have : 0 < (1 - q ^ (m + 1)) * (1 - q ^ m) := by nlinarith
      nlinarith
    have h1q : 0 < (1 + q) * (1 - q) ^ 2 := mul_pos (by linarith) hq1
    by_contra hD
    push Not at hD
    nlinarith

-- Sums of the first integers and of their squares.
private lemma sum_range_cast (m : ℕ) : ∑ i ∈ range m, (i : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cast_sq (m : ℕ) :
    ∑ i ∈ range m, (i : ℝ) ^ 2 = m * (m - 1) * (2 * m - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

-- `n ∑ q^{2i} - (∑ q^i)² = (1 - q)² ∑∑ (G_i - G_j)² / 2` with `G_k = ∑_{l<k} q^l`.
private lemma spread_factor (q : ℝ) (m : ℕ) :
    m * ∑ i ∈ range m, q ^ (2 * i) - (∑ i ∈ range m, q ^ i) ^ 2 =
      (1 - q) ^ 2 * (∑ i ∈ range m, ∑ j ∈ range m,
        (∑ l ∈ range i, q ^ l - ∑ l ∈ range j, q ^ l) ^ 2) / 2 := by
  have hG : ∀ k, q ^ k = 1 - (1 - q) * ∑ l ∈ range k, q ^ l := fun k => by
    have := geom_sum_mul q k
    linarith
  have h1 := sum_sum_sub_sq (fun i => q ^ i) m
  have h2 : ∀ i j, (q ^ i - q ^ j) ^ 2 =
      (1 - q) ^ 2 * (∑ l ∈ range i, q ^ l - ∑ l ∈ range j, q ^ l) ^ 2 := fun i j => by
    rw [hG i, hG j]
    ring
  simp only [h2, ← mul_sum] at h1
  have h3 : ∑ i ∈ range m, (q ^ i) ^ 2 = ∑ i ∈ range m, q ^ (2 * i) :=
    sum_congr rfl fun i _ => by ring
  rw [h3] at h1
  linarith

-- The ratio of the two sums in closed form, for `-1 < q < 1`.
private lemma ratio_closed (hn : 1 ≤ n) {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1) :
    (n * ∑ i ∈ range n, q ^ (2 * i) - (∑ i ∈ range n, q ^ i) ^ 2) /
        ∑ i ∈ range n, q ^ (2 * i) =
      n - (1 + q) * (1 - q ^ n) / ((1 - q) * (1 + q ^ n)) ∧
    ∑ i ∈ range n, q ^ (2 * i) * (1 - q ^ 2) = 1 - q ^ (2 * n) := by
  have hqn : |q ^ n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) (abs_lt.2 ⟨hq1, hq2⟩) (by omega)
  have hqn1 : 1 - q ^ n ≠ 0 := by have := (abs_lt.1 hqn).2; linarith
  have hqn2 : 1 + q ^ n ≠ 0 := by have := (abs_lt.1 hqn).1; linarith
  have h1q : 1 - q ≠ 0 := by linarith
  have h1q' : 1 + q ≠ 0 := by linarith
  have hS1 : ∑ i ∈ range n, q ^ i * (1 - q) = 1 - q ^ n := by
    have := geom_sum_mul q n
    rw [← sum_mul]
    linarith
  have hS2 : ∑ i ∈ range n, q ^ (2 * i) * (1 - q ^ 2) = 1 - q ^ (2 * n) := by
    have := geom_sum_mul (q ^ 2) n
    simp only [← pow_mul] at this
    rw [← sum_mul]
    linarith
  refine ⟨?_, hS2⟩
  rw [← sum_mul] at hS1 hS2
  have e1 : ∑ i ∈ range n, q ^ i = (1 - q ^ n) / (1 - q) := by
    rw [eq_div_iff h1q]; exact hS1
  have e2 : ∑ i ∈ range n, q ^ (2 * i) = (1 - q ^ n) * (1 + q ^ n) / ((1 - q) * (1 + q)) := by
    rw [eq_div_iff (mul_ne_zero h1q h1q'), show (1 - q ^ n) * (1 + q ^ n) = 1 - q ^ (2 * n) by
      ring, ← hS2]
    ring
  rw [e1, e2]
  field_simp

/-! ### The runs

The examples, the epochs of the reshuffling run and the steps of sampling with replacement. -/

-- The derivative of the example `(h/2)(y₀ - z)²` on `ℝ¹`.
private lemma hasFDerivAt_component (h z : ℝ) (y : Fin 1 → ℝ) :
    HasFDerivAt (fun y : Fin 1 → ℝ => h / 2 * (y 0 - z) ^ 2)
      ((h * (y 0 - z)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) y := by
  have h1 := ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
    (x := y)).sub_const z).pow 2).const_mul (h / 2)
  convert h1 using 1
  · funext v
    simp
  · rw [smul_smul]
    congr 1
    simp
    ring

/-- **For all real $h$ and $c_k$ the example $y \mapsto \frac h2 (y_0 - c_k)^2$ on $\mathbb R^1$ is
differentiable.** Here $y_0$ is the coordinate of a point $y$ of $\mathbb R^1$, $h$ is a real number
and $c_k$ is the real centre of example $k$.

Source: derived here. -/
theorem differentiable_components (h : ℝ) (c : Fin n → ℝ) (k : Fin n) :
    Differentiable ℝ fun y : Fin 1 → ℝ => h / 2 * (y 0 - c k) ^ 2 :=
  fun y => (hasFDerivAt_component h (c k) y).differentiableAt

-- The run of reshuffling on the examples `(h/2)(y₀ - c_k)²`.
private noncomputable def runOf [NeZero n] (h : ℝ) {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ)
    (x₀ : Fin 1 → ℝ) (T : ℕ) : RandomReshufflingData n 1 T :=
  (randomReshuffling (fun k (y : Fin 1 → ℝ) => h / 2 * (y 0 - c k) ^ 2)
    (differentiable_components h c) η hη x₀ T).val

-- The end of an epoch along the order `σ` from the number `y`.
private noncomputable def epochValue (h η : ℝ) (c : Fin n → ℝ) (y : ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  (∑ k, c k) / n + (1 - η * h) ^ n * (y - (∑ k, c k) / n) +
    ∑ i : Fin n, (1 - η * h) ^ (n - 1 - (i : ℕ)) * (η * h * (c (σ i) - (∑ k, c k) / n))

-- `n` affine steps `e_{i+1} = q e_i + b_i`.
private lemma affine_steps (q : ℝ) : ∀ {n : ℕ} (e : Fin (n + 1) → ℝ) (b : Fin n → ℝ),
    (∀ i : Fin n, e i.succ = q * e i.castSucc + b i) →
      e (Fin.last n) = q ^ n * e 0 + ∑ i : Fin n, q ^ (n - 1 - (i : ℕ)) * b i
  | 0, e, b, _ => by simp
  | n + 1, e, b, he => by
    have ih := affine_steps q (fun i : Fin (n + 1) => e i.castSucc) (fun i => b i.castSucc)
      (fun i => he i.castSucc)
    simp only [Fin.castSucc_zero] at ih
    rw [← Fin.succ_last, he (Fin.last n), ih, Fin.sum_univ_castSucc, mul_add, ← mul_assoc,
      ← pow_succ', mul_sum]
    have e1 : ∀ i : Fin n, q * (q ^ (n - 1 - (i : ℕ)) * b i.castSucc) =
        q ^ (n + 1 - 1 - (i.castSucc : ℕ)) * b i.castSucc := by
      intro i
      rw [← mul_assoc, ← pow_succ', Fin.val_castSucc]
      congr 2
      omega
    simp only [e1, Fin.val_last, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul]
    ring

-- The end of an epoch of the run, as a number.
private lemma epoch_last [NeZero n] (h : ℝ) {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ)
    (x₀ : Fin 1 → ℝ) (T : ℕ) (y : Fin 1 → ℝ) (σ : Equiv.Perm (Fin n)) :
    (runOf h hη c x₀ T).epoch y σ (Fin.last n) 0 = epochValue h η c (y 0) σ := by
  set m := (∑ k, c k) / n with hm
  have hstep : ∀ i : Fin n, (runOf h hη c x₀ T).epoch y σ i.succ 0 - m =
      (1 - η * h) * ((runOf h hη c x₀ T).epoch y σ i.castSucc 0 - m) +
        η * h * (c (σ i) - m) := by
    intro i
    rw [runOf, randomReshuffling_epoch_succ_apply y σ i _ (hasFDerivAt_component h (c (σ i)) _) 0]
    simp
    ring
  have h0 : (runOf h hη c x₀ T).epoch y σ 0 0 = y 0 := by
    rw [runOf, randomReshuffling_epoch_zero]
  have key := affine_steps (1 - η * h) (fun i => (runOf h hη c x₀ T).epoch y σ i 0 - m)
    (fun i => η * h * (c (σ i) - m)) hstep
  simp only [h0] at key
  rw [epochValue, ← hm]
  linarith

-- The starts of the epochs along an order history, as in the run.
private noncomputable def starts (E : (Fin 1 → ℝ) → Equiv.Perm (Fin n) → (Fin 1 → ℝ))
    (x₀ : Fin 1 → ℝ) {T : ℕ} (π : Fin T → Equiv.Perm (Fin n)) (t : Fin (T + 1)) :
    Fin 1 → ℝ :=
  Fin.foldl t.val (fun x j => E x (π (Fin.castLE (Nat.le_of_lt_succ t.isLt) j))) x₀

private lemma starts_succ (E : (Fin 1 → ℝ) → Equiv.Perm (Fin n) → (Fin 1 → ℝ))
    (x₀ : Fin 1 → ℝ) {T : ℕ} (π : Fin T → Equiv.Perm (Fin n)) (t : Fin T) :
    starts E x₀ π t.succ = E (starts E x₀ π t.castSucc) (π t) := by
  simp only [starts, Fin.val_succ, Fin.foldl_succ_last]
  rfl

-- The mean under the law of the run is the average over the order histories.
private lemma law_tsum [NeZero n] (h : ℝ) {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ)
    (x₀ : Fin 1 → ℝ) (T : ℕ) (g : (Fin (T + 1) → Fin 1 → ℝ) → ℝ) :
    ∑' ω, ((runOf h hη c x₀ T).law ω).toReal * g ω.2.1 =
      (∑ π : Fin T → Equiv.Perm (Fin n),
        g (starts (fun x σ => (runOf h hη c x₀ T).epoch x σ (Fin.last n)) x₀ π)) /
          (n.factorial : ℝ) ^ T := by
  classical
  set run := runOf h hη c x₀ T with hrun
  set E := fun x σ => run.epoch x σ (Fin.last n)
  let F : (Fin T → Equiv.Perm (Fin n)) → (Fin T → Equiv.Perm (Fin n)) ×
      (Fin (T + 1) → Fin 1 → ℝ) × (Fin T → Fin (n + 1) → Fin 1 → ℝ) :=
    fun π => (π, starts E x₀ π, fun t => run.epoch (starts E x₀ π t.castSucc) (π t))
  have hlaw : ∀ π, run.law (F π) = ((n.factorial ^ T : ℕ) : ENNReal)⁻¹ := by
    intro π
    rw [hrun, runOf, randomReshuffling_law_apply]
    exact ite_eq_left_iff.2 fun hc => absurd ⟨rfl, fun t => ⟨rfl, starts_succ E x₀ π t⟩⟩ hc
  have hzero : ∀ ω ∉ univ.image F, (run.law ω).toReal * g ω.2.1 = 0 := by
    rintro ⟨π, xs, ys⟩ hω
    have : run.law (π, xs, ys) = 0 := by
      rw [hrun, runOf, randomReshuffling_law_apply]
      split_ifs with hc
      · exfalso
        apply hω
        refine mem_image.2 ⟨π, mem_univ _, ?_⟩
        obtain ⟨h0, hs⟩ := hc
        have hx : starts E x₀ π = xs := by
          funext t
          induction t using Fin.induction with
          | zero => exact h0.symm
          | succ t ih =>
            rw [starts_succ, ih, (hs t).2, (hs t).1]
            rfl
        have hy : (fun t => run.epoch (xs t.castSucc) (π t)) = ys := by
          funext t
          rw [(hs t).1]
          rfl
        simp only [F, hx, hy]
      · rfl
    rw [this, ENNReal.toReal_zero, zero_mul]
  rw [tsum_eq_sum hzero, sum_image (fun π _ π' _ hp => congrArg Prod.fst hp)]
  simp only [F, hlaw, ENNReal.toReal_inv, Nat.cast_pow, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]
  rw [← mul_sum]
  field_simp

-- A map that intertwines the steps carries one fold to the other.
private lemma map_foldl {X Y : Type*} (φ : X → Y) : ∀ (m : ℕ) (F : X → Fin m → X)
    (G : Y → Fin m → Y), (∀ x j, φ (F x j) = G (φ x) j) → ∀ x : X,
      φ (Fin.foldl m F x) = Fin.foldl m G (φ x)
  | 0, F, G, _, x => by simp
  | m + 1, F, G, hFG, x => by
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, hFG,
      map_foldl φ m (fun x j => F x j.castSucc) (fun y j => G y j.castSucc)
        (fun x j => hFG x j.castSucc)]

-- The gradient of `(h/2)(w - z)²` on the line.
private lemma gradient_component (h z y : ℝ) :
    gradient (fun w : ℝ => h / 2 * (w - z) ^ 2) y = h * (y - z) := by
  rw [gradient_eq_deriv']
  have hd := (((hasDerivAt_id' y).sub_const z).pow 2).const_mul (h / 2)
  have e : deriv (fun w : ℝ => h / 2 * (w - z) ^ 2) y =
      h / 2 * (((2 : ℕ) : ℝ) * (y - z) ^ (2 - 1) * 1) := hd.deriv
  rw [e]
  norm_num
  ring

-- The iterates depend only on the indices used so far.
private lemma sgmIterate_congr (h η x₀ : ℝ) (c : Fin n → ℝ) {ι ι' : ℕ → Fin n} :
    ∀ N : ℕ, (∀ t < N, ι t = ι' t) →
      sgmIterate (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c ι N =
        sgmIterate (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c ι' N
  | 0, _ => rfl
  | N + 1, hι => by
    simp only [sgmIterate]
    rw [sgmIterate_congr h η x₀ c N (fun t ht => hι t (by omega)), hι N (by omega)]

-- One more index adds one gradient step.
private lemma sgmOutput_snoc [NeZero n] (h η x₀ : ℝ) (c : Fin n → ℝ) (N : ℕ)
    (κ : Fin N → Fin n) (k : Fin n) :
    sgmOutput (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c (N + 1) (Fin.snoc κ k) =
      sgmOutput (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c N κ -
        η * (h * (sgmOutput (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c N κ - c k)) := by
  simp only [sgmOutput, sgmIterate]
  have hN : (if h : N < N + 1 then (Fin.snoc κ k : Fin (N + 1) → Fin n) ⟨N, h⟩ else 0) = k := by
    simp only [Nat.lt_succ_self, ↓reduceDIte]
    exact Fin.snoc_last (α := fun _ => Fin n) (p := κ) (x := k)
  have hc : sgmIterate (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c
      (fun t => if h : t < N + 1 then (Fin.snoc κ k : Fin (N + 1) → Fin n) ⟨t, h⟩ else 0) N =
      sgmIterate (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c
        (fun t => if h : t < N then κ ⟨t, h⟩ else 0) N := by
    refine sgmIterate_congr h η x₀ c N fun t ht => ?_
    simp only [show t < N + 1 by omega, ht, ↓reduceDIte]
    exact Fin.snoc_castSucc (α := fun _ => Fin n) (p := κ) (x := k) (i := ⟨t, ht⟩)
  rw [hN, gradient_component, smul_eq_mul, hc]

-- The mean under the random selection rule is the average over all index sequences.
private lemma integral_indexMeasure [NeZero n] (N : ℕ) (g : (Fin N → Fin n) → ℝ) :
    ∫ κ, g κ ∂(indexMeasure n N) = (∑ κ, g κ) / (n : ℝ) ^ N := by
  rw [integral_fintype Integrable.of_finite]
  have hs : ∀ κ : Fin N → Fin n, (indexMeasure n N).real {κ} = 1 / (n : ℝ) ^ N := by
    intro κ
    rw [measureReal_def, ← Set.univ_pi_singleton, indexMeasure, Measure.pi_pi]
    simp [ProbabilityTheory.uniformOn_univ, ENNReal.toReal_inv, inv_pow]
  simp only [hs, smul_eq_mul, ← mul_sum]
  ring

/-! ### The exact errors and the comparison

The mean squared distance to the mean of the centres after every number of steps or epochs. -/

open MathlibExt.Probability.PermutationPairQuadrature in
-- Over all orders, a weighted sum of centred values has sum `0` and the second moment of
-- sampling without replacement.
private lemma perm_moments (hn : 1 ≤ n) (w d : Fin n → ℝ) (hd : ∑ j, d j = 0) :
    ∑ σ : Equiv.Perm (Fin n), ∑ i, w i * d (σ i) = 0 ∧
    ∑ σ : Equiv.Perm (Fin n), (∑ i, w i * d (σ i)) ^ 2 =
      n.factorial * ((n * ∑ i, w i ^ 2 - (∑ i, w i) ^ 2) * (∑ j, d j ^ 2) / (n * (n - 1))) := by
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · obtain rfl : n = 1 := by omega
    have hd0 : ∀ j, d j = 0 := fun j => by
      rw [Fin.sum_univ_one] at hd; rwa [Subsingleton.elim j 0]
    simp [hd0]
  set wb := (∑ i, w i) / n with hwb
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hge
    linarith
  have hrow : ∀ i, ∑ j, (w i - wb) * d j = 0 := fun i => by rw [← mul_sum, hd, mul_zero]
  have hcol : ∀ j, ∑ i, (w i - wb) * d j = 0 := fun j => by
    rw [← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hwb]
    field_simp
    ring
  obtain ⟨h1, h2⟩ := risk (I := Fin n) 0 (fun _ => 0) (fun _ => 0) (fun i j => (w i - wb) * d j)
    (by simpa using hge) (by simp) (by simp) hrow hcol
  have hU : ∀ σ : Equiv.Perm (Fin n),
      ∑ i, (0 + 0 + 0 + (w i - wb) * d (σ i)) = ∑ i, w i * d (σ i) := by
    intro σ
    have hσ : ∑ i, d (σ i) = 0 := by rw [Equiv.sum_comp σ d, hd]
    simp only [zero_add, sub_mul, sum_sub_distrib, ← mul_sum, hσ, mul_zero, sub_zero]
  have hM : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [hU, Fintype.card_fin, hM, sub_zero] at h1 h2
  have hv : ∑ i, (w i - wb) ^ 2 = ∑ i, w i ^ 2 - (∑ i, w i) ^ 2 / n := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hwb]
    field_simp
    ring
  have hsq : ∑ i, ∑ j, ((w i - wb) * d j) ^ 2 =
      (∑ i, w i ^ 2 - (∑ i, w i) ^ 2 / n) * ∑ j, d j ^ 2 := by
    simp only [mul_pow, ← mul_sum]
    rw [← sum_mul, hv]
  have hdiv : ∀ σ : Equiv.Perm (Fin n),
      ((∑ i, w i * d (σ i)) / n) ^ 2 = (∑ i, w i * d (σ i)) ^ 2 / n ^ 2 := fun σ => div_pow _ _ _
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hge
    linarith
  rw [hsq] at h2
  simp only [hdiv, ← sum_div] at h1 h2
  constructor
  · field_simp at h1
    simpa using h1
  · field_simp at h2 ⊢
    linear_combination h2

-- One step averaged over the index.
private lemma sum_step_sq (h η y : ℝ) (c : Fin n → ℝ) (hn : n ≠ 0) (m : ℝ)
    (hm : m = (∑ k, c k) / n) :
    ∑ k, (y - η * (h * (y - c k)) - m) ^ 2 =
      n * ((1 - η * h) ^ 2 * (y - m) ^ 2 + (η * h) ^ 2 * ((∑ k, (c k - m) ^ 2) / n)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hd : ∑ k, (c k - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
    field_simp
    ring
  have e : ∀ k, (y - η * (h * (y - c k)) - m) ^ 2 = (1 - η * h) ^ 2 * (y - m) ^ 2 +
      2 * ((1 - η * h) * (y - m) * (η * h)) * (c k - m) + (η * h) ^ 2 * (c k - m) ^ 2 :=
    fun k => by ring
  simp only [e, sum_add_distrib, ← mul_sum, hd, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_zero, add_zero]
  field_simp

/-- **After $N$ steps of stochastic gradient descent on independent uniformly drawn examples
$\frac h2 (w - c_k)^2$ of the same curvature $h$, the mean of $(x_N - \bar c)^2$ is
$q^{2N} (x_0 - \bar c)^2 + (\eta h)^2 s^2 \sum_{j<N} q^{2j}$ with $q = 1 - \eta h$.** Let $n \ge 1$,
let $h$, $\eta$, $x_0$ and $c_1, \dots, c_n$ be real numbers, $\bar c = \frac1n \sum_k c_k$,
$s^2 = \frac1n \sum_k (c_k - \bar c)^2$ and $q = 1 - \eta h$. Stochastic gradient descent with the
step $\eta$ on the examples $f_k(w) = \frac h2 (w - c_k)^2$ draws $k_0, k_1, \dots$ independently
and uniformly from $\{1, \dots, n\}$ and sets $x_{t+1} = x_t - \eta h (x_t - c_{k_t})$, the step
along $-f_{k_t}'(x_t)$. Then for every $N$, the mean of $(x_N - \bar c)^2$ over the indices
$k_0, \dots, k_{N-1}$ is
$$q^{2N} (x_0 - \bar c)^2 + (\eta h)^2 s^2 \sum_{j<N} q^{2j}.$$
For $N = 0$ the sum is empty.

Source: derived here. The method is the stochastic gradient method with indices drawn uniformly
at random, as in M. Hardt, B. Recht and Y. Singer, *Train faster, generalize better: stability of
stochastic gradient descent*, ICML 2016, Section 3. -/
theorem replacement_mean_error [NeZero n] (h η : ℝ) (c : Fin n → ℝ) (x₀ : ℝ) (N : ℕ) :
    let m := (∑ k, c k) / n
    let q := 1 - η * h
    ∫ κ, (sgmOutput (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c N κ - m) ^ 2
        ∂(indexMeasure n N) =
      q ^ (2 * N) * (x₀ - m) ^ 2 +
        (η * h) ^ 2 * ((∑ k, (c k - m) ^ 2) / n) * ∑ j ∈ range N, q ^ (2 * j) := by
  intro m q
  have hn : n ≠ 0 := NeZero.ne n
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [integral_indexMeasure]
  induction N with
  | zero => simp [sgmOutput, sgmIterate]
  | succ N ih =>
    rw [← (Fin.snocEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, sum_comm]
    simp only [Fin.snocEquiv_apply, sgmOutput_snoc, sum_step_sq h η _ c hn m rfl]
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ]
    simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have ih' : ∑ κ : Fin N → Fin n,
        (sgmOutput (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c N κ - m) ^ 2 =
        (n : ℝ) ^ N * (q ^ (2 * N) * (x₀ - m) ^ 2 +
          (η * h) ^ 2 * ((∑ k, (c k - m) ^ 2) / n) * ∑ j ∈ range N, q ^ (2 * j)) := by
      rw [← ih]; field_simp
    have hs : ∑ j ∈ range N, q ^ (2 * (j + 1)) = q ^ 2 * ∑ j ∈ range N, q ^ (2 * j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [ih', sum_range_succ', hs]
    dsimp only [q]
    field_simp
    ring

-- One epoch averaged over the orders.
private lemma perm_avg [NeZero n] (h η : ℝ) (c : Fin n → ℝ) (y m : ℝ)
    (hm : m = (∑ k, c k) / n) :
    ∑ σ : Equiv.Perm (Fin n), (epochValue h η c y σ - m) ^ 2 =
      n.factorial * ((1 - η * h) ^ (2 * n) * (y - m) ^ 2 +
        (η * h) ^ 2 * ((∑ k, (c k - m) ^ 2) / n) *
          ((n * ∑ i ∈ range n, (1 - η * h) ^ (2 * i) -
            (∑ i ∈ range n, (1 - η * h) ^ i) ^ 2) / (n - 1))) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  set q := 1 - η * h with hq
  have hd : ∑ j, (c j - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
    field_simp
    ring
  obtain ⟨h1, h2⟩ := perm_moments hn (fun i => q ^ (n - 1 - (i : ℕ))) (fun j => c j - m) hd
  have hS1 := sum_pow_rev (n := n) q 1
  have hS2 := sum_pow_rev (n := n) q 2
  simp only [pow_one, one_mul] at hS1
  have e : ∀ σ : Equiv.Perm (Fin n), epochValue h η c y σ - m =
      q ^ n * (y - m) + η * h * ∑ i : Fin n, q ^ (n - 1 - (i : ℕ)) * (c (σ i) - m) := by
    intro σ
    rw [epochValue, ← hm, ← hq, mul_sum]
    simp only [mul_left_comm (η * h)]
    ring
  have e2 : ∀ σ : Equiv.Perm (Fin n), (epochValue h η c y σ - m) ^ 2 =
      (q ^ n * (y - m)) ^ 2 +
        2 * (q ^ n * (y - m) * (η * h)) * ∑ i : Fin n, q ^ (n - 1 - (i : ℕ)) * (c (σ i) - m) +
        (η * h) ^ 2 * (∑ i : Fin n, q ^ (n - 1 - (i : ℕ)) * (c (σ i) - m)) ^ 2 := by
    intro σ
    rw [e σ]
    ring
  simp only [e2, sum_add_distrib, ← mul_sum, h1, h2, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero, hS1, hS2]
  rw [mul_pow, ← pow_mul, mul_comm n 2]
  field_simp

-- Epochs averaged over all order histories.
private lemma fold_avg [NeZero n] (h η : ℝ) (c : Fin n → ℝ) (x m : ℝ)
    (hm : m = (∑ k, c k) / n) (T : ℕ) :
    (∑ π : Fin T → Equiv.Perm (Fin n),
        (Fin.foldl T (fun y j => epochValue h η c y (π j)) x - m) ^ 2) /
          (n.factorial : ℝ) ^ T =
      (1 - η * h) ^ (2 * n * T) * (x - m) ^ 2 + (η * h) ^ 2 * ((∑ k, (c k - m) ^ 2) / n) *
        ((n * ∑ i ∈ range n, (1 - η * h) ^ (2 * i) - (∑ i ∈ range n, (1 - η * h) ^ i) ^ 2) /
          (n - 1)) * ∑ j ∈ range T, (1 - η * h) ^ (2 * n * j) := by
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  induction T with
  | zero => simp
  | succ T ih =>
    rw [← (Fin.snocEquiv fun _ => Equiv.Perm (Fin n)).sum_comp, Fintype.sum_prod_type, sum_comm]
    simp only [Fin.snocEquiv_apply, Fin.foldl_succ_last, Fin.snoc_castSucc, Fin.snoc_last]
    simp only [perm_avg h η c _ m hm, ← mul_sum, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_perm, nsmul_eq_mul, Nat.cast_pow]
    have ih' : ∑ π : Fin T → Equiv.Perm (Fin n),
        (Fin.foldl T (fun y j => epochValue h η c y (π j)) x - m) ^ 2 =
        (n.factorial : ℝ) ^ T * ((1 - η * h) ^ (2 * n * T) * (x - m) ^ 2 +
          (η * h) ^ 2 * ((∑ k, (c k - m) ^ 2) / n) *
            ((n * ∑ i ∈ range n, (1 - η * h) ^ (2 * i) -
              (∑ i ∈ range n, (1 - η * h) ^ i) ^ 2) / (n - 1)) *
            ∑ j ∈ range T, (1 - η * h) ^ (2 * n * j)) := by
      rw [← ih]
      field_simp
    have hs : ∑ j ∈ range T, (1 - η * h) ^ (2 * n * (j + 1)) =
        (1 - η * h) ^ (2 * n) * ∑ j ∈ range T, (1 - η * h) ^ (2 * n * j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [ih', sum_range_succ', hs]
    field_simp
    ring

/-- **After $T$ epochs of random reshuffling with a step $\eta > 0$ on $n \ge 1$ examples of the
same curvature $h$, the mean of $(z_T - \bar c)^2$ is
$q^{2nT} (\xi - \bar c)^2 + (\eta h)^2 s^2 \frac{n S_2 - S_1^2}{n - 1} \sum_{j<T} q^{2nj}$.** Let
$n \ge 1$, let $h$, $\xi$ and $c_1, \dots, c_n$ be real numbers and $\eta > 0$. The examples are
$f_k(y) = \frac h2 (y_0 - c_k)^2$ for points $y$ of $\mathbb R^1$ with coordinate $y_0$. Random
reshuffling starts at the point with coordinate $\xi$; in each epoch it draws an order $\pi$ of the
$n$ examples uniformly, independently of the other epochs, and takes the $n$ gradient steps of
$f_{\pi(1)}, \dots, f_{\pi(n)}$ with the step $\eta$, each of which maps the coordinate $y_0$ to
$y_0 - \eta h (y_0 - c_{\pi(i)})$. Let $z_T$ be the coordinate of the point after $T$ epochs,
$\bar c = \frac1n \sum_k c_k$, $s^2 = \frac1n \sum_k (c_k - \bar c)^2$, $q = 1 - \eta h$,
$S_1 = \sum_{i<n} q^i$ and $S_2 = \sum_{i<n} q^{2i}$. Then the mean of $(z_T - \bar c)^2$ under the
law of the run is
$$q^{2nT} (\xi - \bar c)^2 + (\eta h)^2 s^2 \frac{n S_2 - S_1^2}{n - 1} \sum_{j<T} q^{2nj}.$$
For $n = 1$ the quotient by $n - 1 = 0$ is read as $0$; then also $s^2 = 0$.

Source: in substance, for centres $\pm a$, the computation of the error of an epoch through the
second moment of a weighted sum along a uniform order is in I. Safran and O. Shamir, *How good is
SGD with random shuffling?*, COLT 2020. Derived here: this formula for all centres and steps and
every number of epochs, with its proof. The method is random reshuffling, K. Mishchenko, A. Khaled
and P. Richtárik, *Random Reshuffling: Simple Analysis with Vast Improvements*, NeurIPS 2020,
Algorithm 1. -/
theorem reshuffling_mean_error [NeZero n] (h : ℝ) {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ)
    (x₀ : Fin 1 → ℝ) (T : ℕ) :
    let m := (∑ k, c k) / n
    let q := 1 - η * h
    ∑' ω, ((randomReshuffling (fun k (y : Fin 1 → ℝ) => h / 2 * (y 0 - c k) ^ 2)
        (differentiable_components h c) η hη x₀ T).val.law ω).toReal *
          (ω.2.1 (Fin.last T) 0 - m) ^ 2 =
      q ^ (2 * n * T) * (x₀ 0 - m) ^ 2 + (η * h) ^ 2 * ((∑ k, (c k - m) ^ 2) / n) *
        ((n * ∑ l ∈ range n, q ^ (2 * l) - (∑ l ∈ range n, q ^ l) ^ 2) / (n - 1)) *
          ∑ j ∈ range T, q ^ (2 * n * j) := by
  intro m q
  have key := law_tsum h hη c x₀ T (fun xs => (xs (Fin.last T) 0 - m) ^ 2)
  simp only [runOf] at key
  rw [key]
  have hlast : ∀ π : Fin T → Equiv.Perm (Fin n),
      starts (fun x σ => (runOf h hη c x₀ T).epoch x σ (Fin.last n)) x₀ π (Fin.last T) 0 =
        Fin.foldl T (fun y j => epochValue h η c y (π j)) (x₀ 0) := by
    intro π
    exact map_foldl (fun x : Fin 1 → ℝ => x 0) T _ _
      (fun x j => epoch_last h hη c x₀ T x (π j)) x₀
  simp only [runOf] at hlast
  simp only [hlast]
  exact fold_avg h η c (x₀ 0) m rfl T

/-- **For $n \ge 2$ examples of the same curvature $h \ne 0$ whose centres are not all equal, a step
$\eta > 0$ and $T \ge 1$ epochs from the same start, random reshuffling is better, equal or worse in
mean squared distance to the mean $\bar c$ of the centres than $nT$ steps with replacement according
as $\eta h$ is below, at or above $1$.** Let $n \ge 2$, let $c_1, \dots, c_n$ be real numbers not
all equal, $\bar c = \frac1n \sum_k c_k$, $h \ne 0$, $\eta > 0$, $\xi$ real and $T \ge 1$. Both
methods use the step $\eta$ on the examples $f_k(w) = \frac h2 (w - c_k)^2$, and each step on
example $k$ maps $w$ to $w - \eta h (w - c_k)$. Let $R$ be the mean of $(z_T - \bar c)^2$, where
$z_T$ is the point after $T$ epochs of random reshuffling from $\xi$ (in each epoch an order of the
$n$ examples drawn uniformly, independently of the other epochs, and one step on each example in
this order), and let $W$ be the mean of $(x_{nT} - \bar c)^2$, where $x_{nT}$ is the point after
$nT$ steps from $\xi$ on examples drawn independently and uniformly. Then:

1. $R < W$ if and only if $\eta h < 1$;
2. $R = W$ if and only if $\eta h = 1$;
3. $W < R$ if and only if $\eta h > 1$.

Source: derived here. -/
theorem reshuffling_versus_replacement [NeZero n] (hn : 2 ≤ n) {h η : ℝ} (hh : h ≠ 0)
    (hη : 0 < η) (c : Fin n → ℝ) (hc : ∃ k l, c k ≠ c l) (x₀ : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    let m := (∑ k, c k) / n
    let RR := ∑' ω, ((randomReshuffling (fun k (y : Fin 1 → ℝ) => h / 2 * (y 0 - c k) ^ 2)
        (differentiable_components h c) η hη (fun _ => x₀) T).val.law ω).toReal *
          (ω.2.1 (Fin.last T) 0 - m) ^ 2
    let WR := ∫ κ, (sgmOutput (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c (n * T) κ -
        m) ^ 2 ∂(indexMeasure n (n * T))
    (RR < WR ↔ η * h < 1) ∧ (RR = WR ↔ η * h = 1) ∧ (WR < RR ↔ 1 < η * h) := by
  intro m RR WR
  have hRR : RR = _ := reshuffling_mean_error h hη c (fun _ => x₀) T
  have hWR : WR = _ := replacement_mean_error h η c x₀ (n * T)
  set q := 1 - η * h with hq
  set S1 := ∑ i ∈ range n, q ^ i
  set S2 := ∑ i ∈ range n, q ^ (2 * i)
  set s2 := (∑ k, (c k - m) ^ 2) / n
  set G := ∑ j ∈ range T, q ^ (2 * n * j)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs2 : 0 < s2 := by
    obtain ⟨k, l, hkl⟩ := hc
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ m := by
      by_contra hall
      push Not at hall
      exact hkl ((hall k).trans (hall l).symm)
    exact div_pos (sum_pos' (fun i _ => sq_nonneg _)
      ⟨j, mem_univ j, sq_pos_iff.2 (sub_ne_zero.2 hj)⟩) hn0
  have hG : 1 ≤ G := by
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    rw [show G = ∑ j ∈ range (T' + 1), q ^ (2 * n * j) from rfl, sum_range_succ']
    have : 0 ≤ ∑ j ∈ range T', q ^ (2 * n * (j + 1)) := sum_nonneg fun j _ => by
      rw [mul_assoc, pow_mul]; positivity
    simp only [mul_zero, pow_zero]
    linarith
  have hblock : ∑ j ∈ range (n * T), q ^ (2 * j) = S2 * G := by
    have := sum_range_mul_pow (q ^ 2) n T
    simp only [← pow_mul] at this
    rw [this]
  have hηh : 0 < (η * h) ^ 2 := by positivity
  have hdiff : RR - WR = (η * h) ^ 2 * s2 * G / (n - 1) * (S2 - S1 ^ 2) := by
    rw [hRR, hWR, hblock]
    field_simp
    ring
  have hK : 0 < (η * h) ^ 2 * s2 * G / (n - 1) := by positivity
  rcases lt_trichotomy (η * h) 1 with hlt | heq | hgt
  · have hS := sq_sum_sub_sum_pos hn (show 0 < q by rw [hq]; linarith)
    have : RR < WR := by nlinarith
    refine ⟨iff_of_true this hlt, iff_of_false this.ne hlt.ne, iff_of_false ?_ ?_⟩ <;>
      intro h' <;> linarith
  · have hq0 : q = 0 := by rw [hq, heq]; ring
    have hS : S2 = S1 ^ 2 := by
      change ∑ i ∈ range n, q ^ (2 * i) = (∑ i ∈ range n, q ^ i) ^ 2
      rw [hq0]
      exact sq_sum_eq_sum_zero (by omega)
    have : RR = WR := by
      have : RR - WR = 0 := by rw [hdiff, hS]; ring
      linarith
    refine ⟨iff_of_false this.not_lt heq.not_lt, iff_of_true this heq, iff_of_false ?_ ?_⟩ <;>
      intro h' <;> linarith
  · have hS := sq_sum_sub_sum_neg hn (show q < 0 by rw [hq]; linarith)
    have : WR < RR := by nlinarith
    refine ⟨iff_of_false ?_ ?_, iff_of_false this.ne' hgt.ne', iff_of_true this hgt⟩ <;>
      intro h' <;> linarith

/-! ### The limits

The limits of the two errors for $0 < \eta h < 2$ and their ratio for small steps. -/

/-- **For a step $\eta > 0$ with $0 < \eta h < 2$ on $n \ge 1$ examples of the same curvature $h$,
the mean squared distances to $\bar c$ of random reshuffling and of sampling with replacement tend
to $L_R$ and $L_W$, and $L_R = \rho(q) L_W$ when $n \ge 2$.** Let $n \ge 1$, let
$c_1, \dots, c_n$, $h$ and $\xi$ be real numbers and $\eta > 0$ with $0 < \eta h < 2$. Both methods
use the step $\eta$ on the examples $f_k(w) = \frac h2 (w - c_k)^2$, and each step on example $k$
maps $w$ to $w - \eta h (w - c_k)$. Let $\bar c = \frac1n \sum_k c_k$,
$s^2 = \frac1n \sum_k (c_k - \bar c)^2$, $q = 1 - \eta h$, $S_1 = \sum_{i<n} q^i$ and
$S_2 = \sum_{i<n} q^{2i}$. Then:

1. the mean of $(z_T - \bar c)^2$, where $z_T$ is the point after $T$ epochs of random reshuffling
   from $\xi$ (in each epoch an order of the examples drawn uniformly, independently of the other
   epochs, and one step on each example in this order), tends as $T \to \infty$ to
   $L_R = (\eta h)^2 s^2 \frac{n S_2 - S_1^2}{(n - 1)(1 - q^{2n})}$, with the quotient by $n - 1$
   read as $0$ when $n = 1$;
2. the mean of $(x_N - \bar c)^2$, where $x_N$ is the point after $N$ steps from $\xi$ on examples
   drawn independently and uniformly, tends as $N \to \infty$ to
   $L_W = (\eta h)^2 s^2 / (1 - q^2)$;
3. if $n \ge 2$, then $L_R = \rho(q) L_W$ with
   $\rho(q) = \bigl(n - \frac{(1 + q)(1 - q^n)}{(1 - q)(1 + q^n)}\bigr) / (n - 1)$.

Source: derived here. -/
theorem reshuffling_limits [NeZero n] {h η : ℝ} (hη : 0 < η) (h0 : 0 < η * h)
    (h2 : η * h < 2) (c : Fin n → ℝ) (x₀ : ℝ) :
    let m := (∑ k, c k) / n
    let q := 1 - η * h
    let s2 := (∑ k, (c k - m) ^ 2) / n
    let LR := (η * h) ^ 2 * s2 *
      ((n * ∑ l ∈ range n, q ^ (2 * l) - (∑ l ∈ range n, q ^ l) ^ 2) / (n - 1)) /
        (1 - q ^ (2 * n))
    let LW := (η * h) ^ 2 * s2 / (1 - q ^ 2)
    Tendsto (fun T => ∑' ω, ((randomReshuffling
        (fun k (y : Fin 1 → ℝ) => h / 2 * (y 0 - c k) ^ 2) (differentiable_components h c) η hη
          (fun _ => x₀) T).val.law ω).toReal * (ω.2.1 (Fin.last T) 0 - m) ^ 2) atTop (𝓝 LR) ∧
    Tendsto (fun N => ∫ κ, (sgmOutput (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c N κ -
        m) ^ 2 ∂(indexMeasure n N)) atTop (𝓝 LW) ∧
    (2 ≤ n → LR = (n - (1 + q) * (1 - q ^ n) / ((1 - q) * (1 + q ^ n))) / (n - 1) * LW) := by
  intro m q s2 LR LW
  have hq1 : -1 < q := by simp only [q]; linarith
  have hq2 : q < 1 := by simp only [q]; linarith
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hr0 : 0 ≤ q ^ 2 := sq_nonneg q
  have hr1 : q ^ 2 < 1 := by nlinarith
  have hR0 : 0 ≤ (q ^ 2) ^ n := pow_nonneg hr0 n
  have hR1 : (q ^ 2) ^ n < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  refine ⟨?_, ?_, fun hn2 => ?_⟩
  · have e : ∀ T, ∑' ω, ((randomReshuffling
        (fun k (y : Fin 1 → ℝ) => h / 2 * (y 0 - c k) ^ 2) (differentiable_components h c) η hη
          (fun _ => x₀) T).val.law ω).toReal * (ω.2.1 (Fin.last T) 0 - m) ^ 2 =
        ((q ^ 2) ^ n) ^ T * (x₀ - m) ^ 2 + (η * h) ^ 2 * s2 *
          ((n * ∑ i ∈ range n, q ^ (2 * i) - (∑ i ∈ range n, q ^ i) ^ 2) / (n - 1)) *
            ∑ j ∈ range T, ((q ^ 2) ^ n) ^ j := by
      intro T
      rw [reshuffling_mean_error h hη c (fun _ => x₀) T]
      simp only [← pow_mul]
      rfl
    simp only [e]
    have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1).mul_const ((x₀ - m) ^ 2)).add
      (((hasSum_geometric_of_lt_one hR0 hR1).tendsto_sum_nat).const_mul ((η * h) ^ 2 * s2 *
        ((n * ∑ i ∈ range n, q ^ (2 * i) - (∑ i ∈ range n, q ^ i) ^ 2) / (n - 1))))
    convert hlim using 2
    simp only [zero_mul, zero_add, LR, ← pow_mul, div_eq_mul_inv]
  · have e : ∀ N, ∫ κ, (sgmOutput (fun w z => h / 2 * (w - z) ^ 2) (fun _ => η) x₀ c N κ -
        m) ^ 2 ∂(indexMeasure n N) =
        (q ^ 2) ^ N * (x₀ - m) ^ 2 + (η * h) ^ 2 * s2 * ∑ j ∈ range N, (q ^ 2) ^ j := by
      intro N
      rw [replacement_mean_error h η c x₀ N]
      simp only [← pow_mul]
      rfl
    simp only [e]
    have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ((x₀ - m) ^ 2)).add
      (((hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat).const_mul ((η * h) ^ 2 * s2))
    convert hlim using 2
    simp only [zero_mul, zero_add, LW, div_eq_mul_inv]
  · obtain ⟨hc1, hc2⟩ := ratio_closed hn hq1 hq2
    have h1q2 : 1 - q ^ 2 ≠ 0 := by linarith
    have hS2 : ∑ i ∈ range n, q ^ (2 * i) ≠ 0 := by
      intro h0'
      rw [← sum_mul, h0', zero_mul] at hc2
      have : q ^ (2 * n) < 1 := by rw [pow_mul]; exact hR1
      linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    rw [← hc1]
    simp only [LR, LW]
    rw [← sum_mul] at hc2
    rw [← hc2]
    field_simp

/-- **For $n \ge 2$, $\rho(1 - \varepsilon) / \varepsilon^2 \to n(n + 1)/12$ as
$\varepsilon \to 0^+$, where
$\rho(q) = \bigl(n - \frac{(1 + q)(1 - q^n)}{(1 - q)(1 + q^n)}\bigr) / (n - 1)$.** Let $n \ge 2$ be
an integer and, for a real number $q$,
$\rho(q) = \bigl(n - \frac{(1 + q)(1 - q^n)}{(1 - q)(1 + q^n)}\bigr) / (n - 1)$, with a quotient by
$0$ read as $0$. Then $\rho(1 - \varepsilon) / \varepsilon^2$ tends to $n(n + 1)/12$ as
$\varepsilon$ tends to $0$ from above.

Source: derived here. -/
theorem reshuffling_small_steps (hn : 2 ≤ n) :
    Tendsto (fun ε : ℝ => ((n : ℝ) - (1 + (1 - ε)) * (1 - (1 - ε) ^ n) /
        ((1 - (1 - ε)) * (1 + (1 - ε) ^ n))) / ((n : ℝ) - 1) / ε ^ 2) (𝓝[>] 0)
      (𝓝 ((n : ℝ) * (n + 1) / 12)) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set Φ : ℝ → ℝ := fun ε => (∑ i ∈ range n, ∑ j ∈ range n,
      (∑ l ∈ range i, (1 - ε) ^ l - ∑ l ∈ range j, (1 - ε) ^ l) ^ 2) /
        (2 * (n - 1) * ∑ i ∈ range n, (1 - ε) ^ (2 * i)) with hΦ
  have hcont : ContinuousAt Φ 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using mul_ne_zero (mul_ne_zero two_ne_zero hn1) hn0
  have hΦ0 : Φ 0 = n * (n + 1) / 12 := by
    simp only [hΦ, sub_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    have := sum_sum_sub_sq (fun i => (i : ℝ)) n
    rw [this, sum_range_cast, sum_range_cast_sq]
    field_simp
    ring
  rw [← hΦ0]
  refine (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with ε hε
  obtain ⟨hc1, -⟩ := ratio_closed (by omega : 1 ≤ n) (q := 1 - ε) (by linarith [hε.2])
    (by linarith [hε.1])
  have hS : 0 < ∑ i ∈ range n, (1 - ε) ^ (2 * i) := by
    refine lt_of_lt_of_le one_pos ?_
    have := single_le_sum (f := fun i => (1 - ε) ^ (2 * i)) (fun i _ => by
      rw [pow_mul]; positivity) (mem_range.2 (by omega : 0 < n))
    simpa using this
  have hε0 : ε ≠ 0 := hε.1.ne'
  rw [← hc1, spread_factor]
  simp only [hΦ, sub_sub_cancel]
  field_simp

end Cslib.MachineLearning.ReshufflingOnQuadratics
