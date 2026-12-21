/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanEntry30
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanSummability

/-!
# Ramanujan's continued fractions of order sixteen and Lambert series identities

We prove the four main theorems of Vanitha–Bulkhali–Chaudhary (INTEGERS 25, 2025, Article A16)
on Lambert series of order sixteen:

* `lambert_order_sixteen_sine_eq_jacobiThetaOne` (Section 5, Lemma 2, Equations (59)–(60)),
* `lambert_order_sixteen_weight_n` (Theorem 3, Equations (62)–(63)),
* `lambert_order_sixteen_legendre_three` (Theorem 4, Equations (64)–(65)),
* `lambert_odd_order_sixteen_eq_continuedFraction` (Theorem 2, Equations (54)–(55)).

The proof establishes the Jacobi triple product, logarithmic derivative, and three-term identity
for `jacobiThetaOneSine`, deduces the master sine Lambert identity by differentiating the
three-term identity, and obtains the three remaining theorems by differentiating at `z = 0`,
evaluating at `z = π / 3`, and evaluating at `(τ + 1 / 4, π / 4)` with Ramanujan's Entry 30.
-/

namespace MetaMathlibExt

@[expose] public section

open MetaMathlibExt.QPochhammer

/-- **Raw Jacobi theta function $\theta_1$.** For complex numbers $z$ and $\tau$, the raw Jacobi
theta function is
$$\theta_1(z \mid \tau) = 2 \sum_{n=0}^{\infty} (-1)^n e^{\pi i \tau (2n+1)^2/4} \sin((2n+1) z)$$
when this series is summable, and $0$ otherwise. With $q = e^{2 \pi i \tau}$, the factor
$e^{\pi i \tau (2n+1)^2/4}$ is $q^{(2n+1)^2/8}$.

The value $0$ for a non-summable series is a convention; it occurs, for example, at $\tau = 0$
and $z = \pi/2$. The intended object is the Jacobi theta function on the upper half-plane
$\operatorname{Im} \tau > 0$, where the series converges for every $z$.

Source: A. Vanitha, Nasser Abdo Saeed Bulkhali, and M. P. Chaudhary, *On a Ramanujan’s
Continued Fraction of Order Sixteen and New Eisenstein Series Identities*, INTEGERS 25 (2025),
Article A16, Section 3, Equation (11). -/
noncomputable def jacobiThetaOneSineRaw (z τ : ℂ) : ℂ :=
  2 * ∑' n : ℕ, (-1) ^ n * Complex.exp (Real.pi * Complex.I * τ * (2 * n + 1) ^ 2 / 4) *
    Complex.sin ((2 * n + 1) * z)

/-- **Jacobi theta function $\theta_1$.** For complex numbers $z$ and $\tau$ with
$\operatorname{Im} \tau > 0$, the Jacobi theta function is
$$\theta_1(z \mid \tau) = 2 \sum_{n=0}^{\infty} (-1)^n e^{\pi i \tau (2n+1)^2/4} \sin((2n+1) z).$$
With $q = e^{2 \pi i \tau}$, the factor $e^{\pi i \tau (2n+1)^2/4}$ is $q^{(2n+1)^2/8}$.

On the upper half-plane $\operatorname{Im} \tau > 0$ the series converges for every $z$.

Source: A. Vanitha, Nasser Abdo Saeed Bulkhali, and M. P. Chaudhary, *On a Ramanujan’s
Continued Fraction of Order Sixteen and New Eisenstein Series Identities*, INTEGERS 25 (2025),
Article A16, Section 3, Equation (11). -/
noncomputable def jacobiThetaOneSine (z τ : ℂ) (_hτ : 0 < τ.im) : ℂ :=
  jacobiThetaOneSineRaw z τ

/-- **The Jacobi theta function $\theta_1$ vanishes at $z = 0$.** For every complex number $\tau$
with $\operatorname{Im} \tau > 0$, the Jacobi theta function satisfies $\theta_1(0 \mid \tau) = 0$.

Source: A. Vanitha, Nasser Abdo Saeed Bulkhali, and M. P. Chaudhary, *On a Ramanujan’s
Continued Fraction of Order Sixteen and New Eisenstein Series Identities*, INTEGERS 25 (2025),
Article A16, Section 3, Equation (11). -/
theorem jacobiThetaOneSine_zero (τ : ℂ) (hτ : 0 < τ.im) : jacobiThetaOneSine 0 τ hτ = 0 := by
  simp [jacobiThetaOneSine, jacobiThetaOneSineRaw]

/-- **Oddness of the Jacobi theta function $\theta_1$.** For all complex numbers $z$ and $\tau$
with $\operatorname{Im} \tau > 0$, the Jacobi theta function satisfies
$\theta_1(-z \mid \tau) = -\theta_1(z \mid \tau)$.

Source: A. Vanitha, Nasser Abdo Saeed Bulkhali, and M. P. Chaudhary, *On a Ramanujan’s
Continued Fraction of Order Sixteen and New Eisenstein Series Identities*, INTEGERS 25 (2025),
Article A16, Section 3, Equation (11). -/
theorem jacobiThetaOneSine_neg (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaOneSine (-z) τ hτ = -jacobiThetaOneSine z τ hτ := by
  simp [jacobiThetaOneSine, jacobiThetaOneSineRaw, Complex.sin_neg, tsum_neg]

namespace ramanujanOrderSixteen_aux

local notation "P" => qPochhammerInfRaw
local notation "θr" => ramanujanThetaRaw

private lemma norm_pow_lt {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq hn

private lemma poch_ne_zero_of_forall {a Q : ℂ} (hQ : ‖Q‖ < 1)
    (ha : ∀ n : ℕ, a * Q ^ n ≠ 1) : P a Q ≠ 0 := by
  simp only [qPochhammerInfRaw_eq_tprod, sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n h
    exact ha n (by linear_combination -h)
  · simpa [norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left ‖a‖

private lemma poch_ne_zero {a Q : ℂ} (ha : ‖a‖ < 1) (hQ : ‖Q‖ < 1) : P a Q ≠ 0 := by
  refine poch_ne_zero_of_forall hQ fun n h => ?_
  have hlt : ‖a * Q ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg a)
      (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans_lt ha
  simp [h] at hlt

private lemma poch_succ (a Q : ℂ) (hQ : ‖Q‖ < 1) :
    P a Q = (1 - a) * P (a * Q) Q := by
  let e : Unit ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun _ => 0) Nat.succ
      invFun := fun n => match n with | 0 => .inl () | k + 1 => .inr k
      left_inv := by rintro (⟨⟩ | n) <;> rfl
      right_inv := by rintro (_ | n) <;> rfl }
  have h1 := hasProd_qPochhammerInf a Q hQ
  have h2 : HasProd (fun n : ℕ => 1 - a * Q ^ (n + 1)) (P (a * Q) Q) :=
    (hasProd_qPochhammerInf (a * Q) Q hQ).congr_fun fun n => by rw [pow_succ']; ring
  have h0 : HasProd (fun _ : Unit => 1 - a) (1 - a) := hasProd_unique _
  have hcomb : HasProd (Sum.elim (fun _ : Unit => 1 - a) (fun n : ℕ => 1 - a * Q ^ (n + 1)))
      ((1 - a) * P (a * Q) Q) := HasProd.sum h0 h2
  have he : HasProd (fun n : ℕ => 1 - a * Q ^ n) ((1 - a) * P (a * Q) Q) := by
    refine (e.hasProd_iff.mp ?_)
    refine hcomb.congr_fun ?_
    rintro (⟨⟩ | n)
    · simp [e]
    · simp [e]
  exact h1.unique he

private lemma poch_split_at (a Q : ℂ) (hQ : ‖Q‖ < 1) (M : ℕ) :
    P a Q = (∏ i ∈ Finset.range M, (1 - a * Q ^ i)) * P (a * Q ^ M) Q := by
  induction M generalizing a with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ', pow_zero, mul_one, poch_succ a Q hQ, ih (a * Q)]
    have hprod : ∏ k ∈ Finset.range M, (1 - a * Q ^ (k + 1)) =
        ∏ k ∈ Finset.range M, (1 - a * Q * Q ^ k) :=
      Finset.prod_congr rfl fun k _ => by rw [pow_succ']; ring
    rw [hprod, show a * Q ^ (M + 1) = a * Q * Q ^ M by rw [pow_succ']; ring]
    ring

/-! ### Logarithmic derivative of `qPochhammerInfRaw u Q` -/

private lemma summable_poch_logDeriv {u Q : ℂ} (hQ : ‖Q‖ < 1) :
    Summable (fun n : ℕ => Q ^ n / (1 - u * Q ^ n)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ‖u‖ * ‖Q‖ ^ M ≤ 1 / 2 := by
    have ht : Filter.Tendsto (fun n : ℕ => ‖u‖ * ‖Q‖ ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ).const_mul ‖u‖
    exact (ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  rw [← summable_nat_add_iff M]
  refine Summable.of_norm_bounded (g := fun n : ℕ => 2 * ‖Q‖ ^ (n + M))
    (((summable_geometric_of_lt_one (norm_nonneg Q) hQ).comp_injective
      (add_left_injective M)).mul_left 2) fun n => ?_
  have hle : ‖u * Q ^ (n + M)‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_pow, pow_add]
    calc
      ‖u‖ * (‖Q‖ ^ n * ‖Q‖ ^ M) = ‖Q‖ ^ n * (‖u‖ * ‖Q‖ ^ M) := by ring
      _ ≤ 1 * (1 / 2) := mul_le_mul (pow_le_one₀ (norm_nonneg Q) hQ.le) hM
          (by positivity) zero_le_one
      _ = 1 / 2 := one_mul _
  have hden : (1 / 2 : ℝ) ≤ ‖1 - u * Q ^ (n + M)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (u * Q ^ (n + M))
    rw [norm_one] at this
    linarith
  rw [norm_div, norm_pow]
  calc
    ‖Q‖ ^ (n + M) / ‖1 - u * Q ^ (n + M)‖ ≤ ‖Q‖ ^ (n + M) / (1 / 2) :=
      div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg Q) _) (by norm_num) hden
    _ = 2 * ‖Q‖ ^ (n + M) := by ring

private lemma hasDerivAt_qPochhammerInfRaw {u₀ Q : ℂ} (hQ : ‖Q‖ < 1)
    (hu₀ : ∀ n : ℕ, u₀ * Q ^ n ≠ 1) :
    HasDerivAt (fun u => P u Q)
      (-P u₀ Q * ∑' n : ℕ, Q ^ n / (1 - u₀ * Q ^ n)) u₀ := by
  -- Choose M so that (‖u₀‖ + 1) * ‖Q‖ ^ M ≤ 1 / 2.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (‖u₀‖ + 1) * ‖Q‖ ^ M ≤ 1 / 2 := by
    have ht : Filter.Tendsto (fun n : ℕ => (‖u₀‖ + 1) * ‖Q‖ ^ n)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ).const_mul (‖u₀‖ + 1)
    exact (ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let t : Set ℂ := Metric.ball u₀ 1
  have hbound : ∀ u ∈ t, ∀ n : ℕ, ‖u * Q ^ (n + M)‖ ≤ 1 / 2 := by
    intro u hu n
    have hdu : ‖u‖ ≤ ‖u₀‖ + 1 := by
      have h1 : ‖u - u₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu
      have h2 := norm_sub_norm_le u u₀
      linarith
    rw [norm_mul, norm_pow, pow_add]
    calc
      ‖u‖ * (‖Q‖ ^ n * ‖Q‖ ^ M) ≤ (‖u₀‖ + 1) * (1 * ‖Q‖ ^ M) := by
        refine mul_le_mul hdu ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg Q) hQ.le) (by positivity)
      _ = (‖u₀‖ + 1) * ‖Q‖ ^ M := by ring
      _ ≤ 1 / 2 := hM
  have hslit : ∀ u ∈ t, ∀ n : ℕ, 1 - u * Q ^ (n + M) ∈ Complex.slitPlane := by
    intro u hu n
    rw [Complex.mem_slitPlane_iff]
    left
    have hb := hbound u hu n
    have hre : (u * Q ^ (n + M)).re ≤ ‖u * Q ^ (n + M)‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have htail_eq : ∀ u ∈ t,
      P (u * Q ^ M) Q = Complex.exp (∑' n : ℕ, Complex.log (1 - u * Q ^ (n + M))) := by
    intro u hu
    have hlog_sum : Summable (fun n : ℕ => Complex.log (1 - u * Q ^ (n + M))) := by
      refine Summable.of_norm_bounded
        (g := fun n : ℕ => (3 / 2) * ((‖u₀‖ + 1) * ‖Q‖ ^ (n + M)))
        ((((summable_geometric_of_lt_one (norm_nonneg Q) hQ).comp_injective
          (add_left_injective M)).mul_left (‖u₀‖ + 1)).mul_left (3 / 2)) fun n => ?_
      have hb : ‖-(u * Q ^ (n + M))‖ ≤ 1 / 2 := by rw [norm_neg]; exact hbound u hu n
      have h1 := Complex.norm_log_one_add_half_le_self hb
      rw [← sub_eq_add_neg, norm_neg] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hdu : ‖u‖ ≤ ‖u₀‖ + 1 := by
        have h1' : ‖u - u₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu
        have := norm_sub_norm_le u u₀; linarith
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right hdu (by positivity)
    have hp : HasProd (fun n : ℕ => 1 - u * Q ^ (n + M))
        (Complex.exp (∑' n : ℕ, Complex.log (1 - u * Q ^ (n + M)))) := by
      refine (hlog_sum.hasSum.cexp).congr_fun fun n => ?_
      exact (Complex.exp_log (Complex.slitPlane_ne_zero (hslit u hu n))).symm
    have hp' : HasProd (fun n : ℕ => 1 - u * Q ^ (n + M)) (P (u * Q ^ M) Q) :=
      (hasProd_qPochhammerInf (u * Q ^ M) Q hQ).congr_fun fun n => by
        rw [pow_add]; ring
    exact hp'.unique hp
  -- Differentiate the log sum on the ball t = Metric.ball u₀ 1.
  have hlog_deriv : HasDerivAt (fun u => ∑' n : ℕ, Complex.log (1 - u * Q ^ (n + M)))
      (∑' n : ℕ, -(Q ^ (n + M)) / (1 - u₀ * Q ^ (n + M))) u₀ := by
    have hu_sum : Summable (fun n : ℕ => 2 * ‖Q‖ ^ (n + M)) :=
      ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).comp_injective
        (add_left_injective M)).mul_left 2
    have hlog0 : Summable (fun n : ℕ => Complex.log (1 - u₀ * Q ^ (n + M))) := by
      refine Summable.of_norm_bounded
        (g := fun n : ℕ => (3 / 2) * ((‖u₀‖ + 1) * ‖Q‖ ^ (n + M)))
        ((((summable_geometric_of_lt_one (norm_nonneg Q) hQ).comp_injective
          (add_left_injective M)).mul_left (‖u₀‖ + 1)).mul_left (3 / 2)) fun n => ?_
      have hb : ‖-(u₀ * Q ^ (n + M))‖ ≤ 1 / 2 := by
        rw [norm_neg]; exact hbound u₀ (Metric.mem_ball_self zero_lt_one) n
      have h1 := Complex.norm_log_one_add_half_le_self hb
      rw [← sub_eq_add_neg, norm_neg] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n u => Complex.log (1 - u * Q ^ (n + M)))
      (g' := fun n u => -(Q ^ (n + M)) / (1 - u * Q ^ (n + M)))
      hu_sum Metric.isOpen_ball (convex_ball u₀ 1).isPreconnected ?_ ?_
      (Metric.mem_ball_self zero_lt_one) hlog0 (Metric.mem_ball_self zero_lt_one)
    · intro n y hy
      have hlin : HasDerivAt (fun u : ℂ => 1 - u * Q ^ (n + M)) (-(Q ^ (n + M))) y := by
        simpa using ((hasDerivAt_id y).mul_const (Q ^ (n + M))).const_sub 1
      exact hlin.clog (hslit y hy n)
    · intro n y hy
      have hden : (1 / 2 : ℝ) ≤ ‖1 - y * Q ^ (n + M)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (y * Q ^ (n + M))
        rw [norm_one] at this
        linarith [hbound y hy n]
      rw [norm_div, norm_neg, norm_pow]
      calc
        ‖Q‖ ^ (n + M) / ‖1 - y * Q ^ (n + M)‖ ≤ ‖Q‖ ^ (n + M) / (1 / 2) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg Q) _) (by norm_num) hden
        _ = 2 * ‖Q‖ ^ (n + M) := by ring
  have htail_deriv : HasDerivAt (fun u => P (u * Q ^ M) Q)
      (P (u₀ * Q ^ M) Q * ∑' n : ℕ, -(Q ^ (n + M)) / (1 - u₀ * Q ^ (n + M))) u₀ := by
    have he := hlog_deriv.cexp
    rw [← htail_eq u₀ (Metric.mem_ball_self zero_lt_one)] at he
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
    exact htail_eq u hu
  -- Differentiate the finite prefix product by induction on M.
  have hfin_deriv : ∀ K : ℕ, HasDerivAt (fun u => ∏ i ∈ Finset.range K, (1 - u * Q ^ i))
      ((∏ i ∈ Finset.range K, (1 - u₀ * Q ^ i)) *
        ∑ i ∈ Finset.range K, -(Q ^ i) / (1 - u₀ * Q ^ i)) u₀ := by
    intro K
    induction K with
    | zero => simpa using hasDerivAt_const u₀ (1 : ℂ)
    | succ K ih =>
      have hstep : HasDerivAt (fun u : ℂ => 1 - u * Q ^ K) (-(Q ^ K)) u₀ := by
        simpa using ((hasDerivAt_id u₀).mul_const (Q ^ K)).const_sub 1
      have hmul := ih.mul hstep
      have heqK : (fun u => ∏ i ∈ Finset.range (K + 1), (1 - u * Q ^ i)) =
          fun u => (∏ i ∈ Finset.range K, (1 - u * Q ^ i)) * (1 - u * Q ^ K) :=
        funext fun u => Finset.prod_range_succ _ K
      rw [heqK]
      convert hmul using 1
      have hne : 1 - u₀ * Q ^ K ≠ 0 := sub_ne_zero.mpr (hu₀ K).symm
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      field_simp [hne]
  -- Multiply finite prefix and tail.
  have hprod := (hfin_deriv M).mul htail_deriv
  have heq : (fun u => P u Q) =
      fun u => (∏ i ∈ Finset.range M, (1 - u * Q ^ i)) * P (u * Q ^ M) Q :=
    funext fun u => poch_split_at u Q hQ M
  rw [heq]
  convert hprod using 1
  have hsum_all := summable_poch_logDeriv (u := u₀) hQ
  have hsplit_sum := (hsum_all.sum_add_tsum_nat_add M).symm
  rw [poch_split_at u₀ Q hQ M, hsplit_sum]
  simp only [neg_div, Finset.sum_neg_distrib, tsum_neg]
  ring

/-! ### Jacobi triple product, derivative, and three-term identity for `jacobiThetaOneSine` -/

private lemma norm_exp_pi_I_mul_lt {τ : ℂ} (hτ : 0 < τ.im) {c : ℝ} (hc : 0 < c) :
    ‖Complex.exp (c * Real.pi * Complex.I * τ)‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (c * Real.pi * Complex.I * τ).re = -(c * Real.pi * τ.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_lt_one_iff]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : 0 < c * Real.pi * τ.im := mul_pos (mul_pos hc hpi) hτ
  linarith

private lemma neg_one_pow_sq_eq (n : ℕ) : (-1 : ℂ) ^ (n * n) = (-1 : ℂ) ^ n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) * (k + k) = 2 * (2 * k * k) := by ring
    have h2 : k + k = 2 * k := by ring
    rw [h1, h2, pow_mul, pow_mul]
    norm_num
  · have h1 : (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 := by ring
    rw [h1, pow_succ, pow_succ, pow_mul, pow_mul]
    norm_num

private lemma jacobiThetaOneSine_term_pos (z τ : ℂ) (n : ℕ) :
    -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4) * Complex.exp (Complex.I * z) *
      ramanujanThetaTerm
        (-Complex.exp (2 * Real.pi * Complex.I * τ) * Complex.exp (2 * Complex.I * z))
        (-Complex.exp (-(2 * Complex.I * z))) (n : ℤ) =
      (-1) ^ n * Complex.exp (Real.pi * Complex.I * τ * (2 * (n : ℂ) + 1) ^ 2 / 4) *
        (-Complex.I * Complex.exp ((2 * (n : ℂ) + 1) * (Complex.I * z))) := by
  set r := Complex.exp (Real.pi * Complex.I * τ / 4)
  set Q := Complex.exp (2 * Real.pi * Complex.I * τ)
  unfold ramanujanThetaTerm
  set u := ((n : ℤ) * ((n : ℤ) + 1) / 2).toNat
  set v := ((n : ℤ) * ((n : ℤ) - 1) / 2).toNat
  have hu : 2 * (u : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) (by decide))]
    exact Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self (n : ℤ))
  have hv : 2 * (v : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have hnn : 0 ≤ (n : ℤ) * ((n : ℤ) - 1) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact mul_nonneg (by positivity) (by omega)
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by decide))]
    exact Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self (n : ℤ))
  have huv_sub : (u : ℤ) - (v : ℤ) = n := by linarith
  have huv_add : u + v = n * n := by
    apply Int.ofNat_inj.mp; push_cast; linarith
  have hsign : (-1 : ℂ) ^ u * (-1 : ℂ) ^ v = (-1 : ℂ) ^ n := by
    rw [← pow_add, huv_add, neg_one_pow_sq_eq]
  have hexp_z : Complex.exp (Complex.I * z) *
      (Complex.exp (2 * Complex.I * z) ^ u * Complex.exp (-(2 * Complex.I * z)) ^ v) =
      Complex.exp ((2 * (n : ℂ) + 1) * (Complex.I * z)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hsubC : (u : ℂ) - (v : ℂ) = (n : ℂ) := by exact_mod_cast huv_sub
    linear_combination 2 * Complex.I * z * hsubC
  have hexp_τ : r * Q ^ u =
      Complex.exp (Real.pi * Complex.I * τ * (2 * (n : ℂ) + 1) ^ 2 / 4) := by
    dsimp only [r, Q]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have huC : 2 * (u : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by exact_mod_cast hu
    linear_combination Real.pi * Complex.I * τ * huC
  have h1 : (-Q * Complex.exp (2 * Complex.I * z)) ^ u =
      (-1 : ℂ) ^ u * (Q ^ u * Complex.exp (2 * Complex.I * z) ^ u) := by
    rw [neg_mul, neg_eq_neg_one_mul, mul_pow, mul_pow]
  have h2 : (-Complex.exp (-(2 * Complex.I * z))) ^ v =
      (-1 : ℂ) ^ v * Complex.exp (-(2 * Complex.I * z)) ^ v := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [h1, h2]
  calc
    -Complex.I * r * Complex.exp (Complex.I * z) *
        ((-1) ^ u * (Q ^ u * Complex.exp (2 * Complex.I * z) ^ u) *
          ((-1) ^ v * Complex.exp (-(2 * Complex.I * z)) ^ v))
      = ((-1) ^ u * (-1) ^ v) * (r * Q ^ u) *
          (-Complex.I * (Complex.exp (Complex.I * z) *
            (Complex.exp (2 * Complex.I * z) ^ u * Complex.exp (-(2 * Complex.I * z)) ^ v))) := by
        ring
    _ = _ := by rw [hsign, hexp_τ, hexp_z]

private lemma jacobiThetaOneSine_term_neg (z τ : ℂ) (n : ℕ) :
    -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4) * Complex.exp (Complex.I * z) *
      ramanujanThetaTerm
        (-Complex.exp (2 * Real.pi * Complex.I * τ) * Complex.exp (2 * Complex.I * z))
        (-Complex.exp (-(2 * Complex.I * z))) (-((n : ℤ) + 1)) =
      (-1) ^ n * Complex.exp (Real.pi * Complex.I * τ * (2 * (n : ℂ) + 1) ^ 2 / 4) *
        (Complex.I * Complex.exp (-((2 * (n : ℂ) + 1) * (Complex.I * z)))) := by
  set r := Complex.exp (Real.pi * Complex.I * τ / 4)
  set Q := Complex.exp (2 * Real.pi * Complex.I * τ)
  unfold ramanujanThetaTerm
  set u := (-((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1) / 2).toNat
  set v := (-((n : ℤ) + 1) * (-((n : ℤ) + 1) - 1) / 2).toNat
  have hu : 2 * (u : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    have he : -((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1) = (n : ℤ) * ((n : ℤ) + 1) := by ring
    dsimp only [u]
    rw [he, Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) (by decide))]
    exact Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self (n : ℤ))
  have hv : 2 * (v : ℤ) = ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
    have he : -((n : ℤ) + 1) * (-((n : ℤ) + 1) - 1) =
        ((n : ℤ) + 1) * ((n : ℤ) + 2) := by ring
    dsimp only [v]
    rw [he, Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) (by decide))]
    exact Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self ((n : ℤ) + 1))
  have huv_sub : (u : ℤ) - (v : ℤ) = -((n : ℤ) + 1) := by linarith
  have huv_add : u + v = (n + 1) * (n + 1) := by
    apply Int.ofNat_inj.mp; push_cast; linarith
  have hsign : (-1 : ℂ) ^ u * (-1 : ℂ) ^ v = -((-1 : ℂ) ^ n) := by
    rw [← pow_add, huv_add, neg_one_pow_sq_eq, pow_succ]
    ring
  have hexp_z : Complex.exp (Complex.I * z) *
      (Complex.exp (2 * Complex.I * z) ^ u * Complex.exp (-(2 * Complex.I * z)) ^ v) =
      Complex.exp (-((2 * (n : ℂ) + 1) * (Complex.I * z))) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hsubC : (u : ℂ) - (v : ℂ) = -((n : ℂ) + 1) := by exact_mod_cast huv_sub
    linear_combination 2 * Complex.I * z * hsubC
  have hexp_τ : r * Q ^ u =
      Complex.exp (Real.pi * Complex.I * τ * (2 * (n : ℂ) + 1) ^ 2 / 4) := by
    dsimp only [r, Q]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have huC : 2 * (u : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by exact_mod_cast hu
    linear_combination Real.pi * Complex.I * τ * huC
  have h1 : (-Q * Complex.exp (2 * Complex.I * z)) ^ u =
      (-1 : ℂ) ^ u * (Q ^ u * Complex.exp (2 * Complex.I * z) ^ u) := by
    rw [neg_mul, neg_eq_neg_one_mul, mul_pow, mul_pow]
  have h2 : (-Complex.exp (-(2 * Complex.I * z))) ^ v =
      (-1 : ℂ) ^ v * Complex.exp (-(2 * Complex.I * z)) ^ v := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [h1, h2]
  calc
    -Complex.I * r * Complex.exp (Complex.I * z) *
        ((-1) ^ u * (Q ^ u * Complex.exp (2 * Complex.I * z) ^ u) *
          ((-1) ^ v * Complex.exp (-(2 * Complex.I * z)) ^ v))
      = -((-1) ^ u * (-1) ^ v) * (r * Q ^ u) *
          (Complex.I * (Complex.exp (Complex.I * z) *
            (Complex.exp (2 * Complex.I * z) ^ u * Complex.exp (-(2 * Complex.I * z)) ^ v))) := by
        ring
    _ = _ := by rw [hsign, hexp_τ, hexp_z]; ring

private def natSumEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun n : ℕ => (n : ℤ)) (fun n : ℕ => -((n : ℤ) + 1))
  invFun := fun k : ℤ => if 0 ≤ k then .inl k.toNat else .inr (-k - 1).toNat
  left_inv := by
    rintro (n | n)
    · simp
    · dsimp only
      have h : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
      simp only [Sum.elim_inr, h, ↓reduceIte]
      congr 1; omega
  right_inv := by
    intro k
    dsimp only
    split_ifs with h <;> simp <;> omega

private lemma two_mul_sin_eq_exp (x : ℂ) :
    2 * Complex.sin x =
      -Complex.I * Complex.exp (Complex.I * x) + Complex.I * Complex.exp (-(Complex.I * x)) := by
  rw [Complex.sin, show x * Complex.I = Complex.I * x by ring,
    show -x * Complex.I = -(Complex.I * x) by ring]
  ring

private lemma jacobiThetaOneSine_eq_ramanujanTheta (z τ : ℂ) (hτ : 0 < τ.im) :
    let r := Complex.exp (Real.pi * Complex.I * τ / 4)
    let Q := Complex.exp (2 * Real.pi * Complex.I * τ)
    jacobiThetaOneSine z τ hτ =
      -Complex.I * r * Complex.exp (Complex.I * z) *
        θr (-Q * Complex.exp (2 * Complex.I * z)) (-Complex.exp (-(2 * Complex.I * z))) := by
  intro r Q
  have hQ_norm : ‖Q‖ < 1 := by
    simpa [Q] using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  have hab : (-Q * Complex.exp (2 * Complex.I * z)) *
      (-Complex.exp (-(2 * Complex.I * z))) = Q := by
    rw [neg_mul, neg_mul_neg, mul_assoc, ← Complex.exp_add]
    simp
  have hs := ramanujanTheta_summable (-Q * Complex.exp (2 * Complex.I * z))
    (-Complex.exp (-(2 * Complex.I * z))) (by rwa [hab])
  -- Split the bilateral sum into n ≥ 0 and n = -(k + 1) < 0.
  let fpos : ℕ → ℂ := fun n =>
    (-1) ^ n * Complex.exp (Real.pi * Complex.I * τ * (2 * (n : ℂ) + 1) ^ 2 / 4) *
      (-Complex.I * Complex.exp ((2 * (n : ℂ) + 1) * (Complex.I * z)))
  let fneg : ℕ → ℂ := fun n =>
    (-1) ^ n * Complex.exp (Real.pi * Complex.I * τ * (2 * (n : ℂ) + 1) ^ 2 / 4) *
      (Complex.I * Complex.exp (-((2 * (n : ℂ) + 1) * (Complex.I * z))))
  have hsum_all := hs.of_norm.hasSum.mul_left (-Complex.I * r * Complex.exp (Complex.I * z))
  have hsum_e := natSumEquivInt.hasSum_iff.mpr hsum_all
  have hcongr : ∀ s : ℕ ⊕ ℕ,
      (-Complex.I * r * Complex.exp (Complex.I * z)) *
        ramanujanThetaTerm (-Q * Complex.exp (2 * Complex.I * z))
          (-Complex.exp (-(2 * Complex.I * z))) (natSumEquivInt s) =
        Sum.elim fpos fneg s := by
    rintro (n | n)
    · exact jacobiThetaOneSine_term_pos z τ n
    · exact jacobiThetaOneSine_term_neg z τ n
  have hsum_elim : HasSum (Sum.elim fpos fneg)
      (-Complex.I * r * Complex.exp (Complex.I * z) *
        θr (-Q * Complex.exp (2 * Complex.I * z)) (-Complex.exp (-(2 * Complex.I * z)))) :=
    hsum_e.congr_fun fun s => (hcongr s).symm
  have hs_pos : Summable fpos := hsum_elim.summable.comp_injective Sum.inl_injective
  have hs_neg : Summable fneg := hsum_elim.summable.comp_injective Sum.inr_injective
  have hts : (∑' n : ℕ, fpos n) + (∑' n : ℕ, fneg n) =
      -Complex.I * r * Complex.exp (Complex.I * z) *
        θr (-Q * Complex.exp (2 * Complex.I * z)) (-Complex.exp (-(2 * Complex.I * z))) :=
    (HasSum.sum hs_pos.hasSum hs_neg.hasSum).unique hsum_elim
  have hts_add : (∑' n : ℕ, 2 * ((-1) ^ n *
        Complex.exp (Real.pi * Complex.I * τ * (2 * (n : ℂ) + 1) ^ 2 / 4) *
        Complex.sin ((2 * (n : ℂ) + 1) * z))) =
      (∑' n : ℕ, fpos n) + (∑' n : ℕ, fneg n) := by
    rw [← hs_pos.tsum_add hs_neg]
    refine tsum_congr fun n => ?_
    dsimp only [fpos, fneg]
    have he1 : Complex.I * ((2 * (n : ℂ) + 1) * z) =
        (2 * (n : ℂ) + 1) * (Complex.I * z) := by ring
    rw [← mul_add, ← he1, ← two_mul_sin_eq_exp ((2 * (n : ℂ) + 1) * z)]
    ring
  rw [jacobiThetaOneSine, jacobiThetaOneSineRaw, ← tsum_mul_left, hts_add, hts]

private lemma jacobiThetaOneSine_eq_qPochhammer (z τ : ℂ) (hτ : 0 < τ.im) :
    let r := Complex.exp (Real.pi * Complex.I * τ / 4)
    let Q := Complex.exp (2 * Real.pi * Complex.I * τ)
    jacobiThetaOneSine z τ hτ =
      -Complex.I * r * Complex.exp (Complex.I * z) *
        (P Q Q * P (Q * Complex.exp (2 * Complex.I * z)) Q *
          P (Complex.exp (-(2 * Complex.I * z))) Q) := by
  intro r Q
  have hQ_norm : ‖Q‖ < 1 := by
    simpa [Q] using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  have hab : (-Q * Complex.exp (2 * Complex.I * z)) *
      (-Complex.exp (-(2 * Complex.I * z))) = Q := by
    rw [neg_mul, neg_mul_neg, mul_assoc, ← Complex.exp_add]; simp
  rw [jacobiThetaOneSine_eq_ramanujanTheta z τ hτ,
    ramanujanThetaRaw_eq_qPochhammerInfRaw (by rwa [hab]), hab]
  simp only [neg_mul, neg_neg]
  ring

private lemma jacobiThetaOneSine_ne_zero_of_strip {z τ : ℂ} (hτ : 0 < τ.im)
    (h1 : 0 < z.im) (h2 : z.im < Real.pi * τ.im) :
    jacobiThetaOneSine z τ hτ ≠ 0 := by
  let r := Complex.exp (Real.pi * Complex.I * τ / 4)
  let Q := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hQ : ‖Q‖ < 1 := by simpa [Q] using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  rw [jacobiThetaOneSine_eq_qPochhammer z τ hτ]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) ?_
  refine mul_ne_zero (mul_ne_zero (poch_ne_zero hQ hQ) ?_) ?_
  · refine poch_ne_zero ?_ hQ
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (2 * Real.pi * Complex.I * τ).re = -(2 * Real.pi * τ.im) := by simp [mul_assoc]
    have hre2 : (2 * Complex.I * z).re = -(2 * z.im) := by simp [mul_assoc]
    rw [hre1, hre2, ← Real.exp_add, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  · refine poch_ne_zero_of_forall hQ fun n h => ?_
    have hnorm : ‖Complex.exp (-(2 * Complex.I * z)) * Q ^ n‖ =
        Real.exp (2 * z.im - 2 * (n : ℝ) * Real.pi * τ.im) := by
      rw [norm_mul, norm_pow, Complex.norm_exp, Complex.norm_exp, ← Real.exp_nat_mul,
        ← Real.exp_add]
      congr 1
      have hre1 : (-(2 * Complex.I * z)).re = 2 * z.im := by simp [mul_assoc]
      have hre2 : (2 * Real.pi * Complex.I * τ).re = -(2 * Real.pi * τ.im) := by simp [mul_assoc]
      rw [hre1, hre2]; ring
    have h1eq : Real.exp (2 * z.im - 2 * (n : ℝ) * Real.pi * τ.im) = 1 := by
      rw [← hnorm, h, norm_one]
    have h0eq : 2 * z.im - 2 * (n : ℝ) * Real.pi * τ.im = 0 :=
      Real.exp_injective (by simpa [Real.exp_zero] using h1eq)
    rcases n with _ | n
    · simp at h0eq; linarith
    · push_cast at h0eq
      have : (0 : ℝ) ≤ (n : ℝ) * (Real.pi * τ.im) := by positivity
      linarith

private lemma hasDerivAt_jacobiThetaOneSine_zero (τ : ℂ) (hτ : 0 < τ.im) :
    HasDerivAt (fun w => jacobiThetaOneSine w τ hτ)
      (2 * Complex.exp (Real.pi * Complex.I * τ / 4) *
        P (Complex.exp (2 * Real.pi * Complex.I * τ))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) ^ 3) 0 := by
  let r := Complex.exp (Real.pi * Complex.I * τ / 4)
  let Q := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hQ : ‖Q‖ < 1 := by simpa [Q] using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  have heq : (fun w => jacobiThetaOneSine w τ hτ) = fun w =>
      (1 - Complex.exp (-(2 * Complex.I * w))) *
        (-Complex.I * r * Complex.exp (Complex.I * w) * P Q Q *
          P (Q * Complex.exp (2 * Complex.I * w)) Q *
          P (Q * Complex.exp (-(2 * Complex.I * w))) Q) := by
    ext w
    rw [jacobiThetaOneSine_eq_qPochhammer w τ hτ,
      poch_succ (Complex.exp (-(2 * Complex.I * w))) Q hQ,
      mul_comm (Complex.exp (-(2 * Complex.I * w))) Q]
    ring
  rw [heq]
  have hfac : HasDerivAt (fun w : ℂ => 1 - Complex.exp (-(2 * Complex.I * w)))
      (2 * Complex.I) 0 := by
    have h1 : HasDerivAt (fun w : ℂ => -(2 * Complex.I) * w) (-(2 * Complex.I)) 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul (-(2 * Complex.I))
    have h2 : (fun w : ℂ => 1 - Complex.exp (-(2 * Complex.I * w))) =
        fun w => 1 - Complex.exp (-(2 * Complex.I) * w) := by ext w; congr 2; ring
    rw [h2]
    simpa using h1.cexp.const_sub 1
  have hQall : ∀ n : ℕ, Q * Q ^ n ≠ 1 := fun n h => by
    have hlt : ‖Q * Q ^ n‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg Q)
        (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans_lt hQ
    simp [h] at hlt
  have hrest_diff : DifferentiableAt ℂ (fun w : ℂ =>
      -Complex.I * r * Complex.exp (Complex.I * w) * P Q Q *
        P (Q * Complex.exp (2 * Complex.I * w)) Q *
        P (Q * Complex.exp (-(2 * Complex.I * w))) Q) 0 := by
    have hp1 : DifferentiableAt ℂ
        (fun w : ℂ => P (Q * Complex.exp (2 * Complex.I * w)) Q) 0 := by
      have h1 : HasDerivAt (fun w : ℂ => 2 * Complex.I * w) (2 * Complex.I) 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul (2 * Complex.I)
      have h2 := h1.cexp.const_mul Q
      have hcomp := (hasDerivAt_qPochhammerInfRaw (u₀ := Q * Complex.exp (2 * Complex.I * 0))
        hQ (by simpa using hQall)).comp (0 : ℂ) h2
      exact hcomp.differentiableAt
    have hp2 : DifferentiableAt ℂ
        (fun w : ℂ => P (Q * Complex.exp (-(2 * Complex.I * w))) Q) 0 := by
      have h1 : HasDerivAt (fun w : ℂ => -(2 * Complex.I) * w) (-(2 * Complex.I)) 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul (-(2 * Complex.I))
      have h2 : HasDerivAt (fun w : ℂ => Q * Complex.exp (-(2 * Complex.I * w)))
          (Q * (Complex.exp (-(2 * Complex.I) * 0) * -(2 * Complex.I))) 0 := by
        have heq' : (fun w : ℂ => Q * Complex.exp (-(2 * Complex.I * w))) =
            fun w => Q * Complex.exp (-(2 * Complex.I) * w) := by ext w; congr 2; ring
        rw [heq']; exact h1.cexp.const_mul Q
      have hcomp := (hasDerivAt_qPochhammerInfRaw
        (u₀ := Q * Complex.exp (-(2 * Complex.I * 0)))
        hQ (by simpa using hQall)).comp (0 : ℂ) h2
      exact hcomp.differentiableAt
    have hexp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.I * w)) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).const_mul Complex.I).cexp).differentiableAt
    exact ((((differentiableAt_const _).mul hexp).mul (differentiableAt_const _)).mul hp1).mul hp2
  have hmul := hfac.mul hrest_diff.hasDerivAt
  convert hmul using 1
  simp only [mul_zero, neg_zero, Complex.exp_zero, sub_self, zero_mul, add_zero, mul_one]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination 2 * r * P Q Q ^ 3 * hI2

private lemma hasDerivAt_jacobiThetaOneSine {w₀ τ : ℂ} (hτ : 0 < τ.im)
    (h1 : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * τ) *
      Complex.exp (2 * Complex.I * w₀) *
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ n ≠ 1)
    (h2 : ∀ n : ℕ, Complex.exp (-(2 * Complex.I * w₀)) *
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ n ≠ 1) :
    let Q := Complex.exp (2 * Real.pi * Complex.I * τ)
    HasDerivAt (fun w => jacobiThetaOneSine w τ hτ)
      (jacobiThetaOneSine w₀ τ hτ * (Complex.I +
        2 * Complex.I * ∑' n : ℕ, Complex.exp (-(2 * Complex.I * w₀)) * Q ^ n /
          (1 - Complex.exp (-(2 * Complex.I * w₀)) * Q ^ n) -
        2 * Complex.I * ∑' n : ℕ, Q * Complex.exp (2 * Complex.I * w₀) * Q ^ n /
          (1 - Q * Complex.exp (2 * Complex.I * w₀) * Q ^ n))) w₀ := by
  intro Q
  let r := Complex.exp (Real.pi * Complex.I * τ / 4)
  have hQ : ‖Q‖ < 1 := by simpa [Q] using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  have heq : (fun w => jacobiThetaOneSine w τ hτ) = fun w =>
      (-Complex.I * r * P Q Q) *
        (Complex.exp (Complex.I * w) *
          (P (Q * Complex.exp (2 * Complex.I * w)) Q *
            P (Complex.exp (-(2 * Complex.I * w))) Q)) := by
    ext w
    rw [jacobiThetaOneSine_eq_qPochhammer w τ hτ]
    ring
  rw [heq]
  have hd_e : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * w))
      (Complex.exp (Complex.I * w₀) * Complex.I) w₀ := by
    simpa [mul_comm] using ((hasDerivAt_id w₀).const_mul Complex.I).cexp
  have hd_p1 : HasDerivAt (fun w : ℂ => P (Q * Complex.exp (2 * Complex.I * w)) Q)
      ((-P (Q * Complex.exp (2 * Complex.I * w₀)) Q *
        ∑' n : ℕ, Q ^ n / (1 - Q * Complex.exp (2 * Complex.I * w₀) * Q ^ n)) *
        (Q * (Complex.exp (2 * Complex.I * w₀) * (2 * Complex.I)))) w₀ := by
    have hinner : HasDerivAt (fun w : ℂ => Q * Complex.exp (2 * Complex.I * w))
        (Q * (Complex.exp (2 * Complex.I * w₀) * (2 * Complex.I))) w₀ := by
      have hlin : HasDerivAt (fun w : ℂ => 2 * Complex.I * w) (2 * Complex.I) w₀ := by
        simpa using (hasDerivAt_id w₀).const_mul (2 * Complex.I)
      exact hlin.cexp.const_mul Q
    exact (hasDerivAt_qPochhammerInfRaw hQ h1).comp w₀ hinner
  have hd_p2 : HasDerivAt (fun w : ℂ => P (Complex.exp (-(2 * Complex.I * w))) Q)
      ((-P (Complex.exp (-(2 * Complex.I * w₀))) Q *
        ∑' n : ℕ, Q ^ n / (1 - Complex.exp (-(2 * Complex.I * w₀)) * Q ^ n)) *
        (Complex.exp (-(2 * Complex.I * w₀)) * -(2 * Complex.I))) w₀ := by
    have hinner : HasDerivAt (fun w : ℂ => Complex.exp (-(2 * Complex.I * w)))
        (Complex.exp (-(2 * Complex.I * w₀)) * -(2 * Complex.I)) w₀ := by
      have hlin : HasDerivAt (fun w : ℂ => -(2 * Complex.I) * w) (-(2 * Complex.I)) w₀ := by
        simpa only [mul_one] using (hasDerivAt_id' w₀).const_mul (-(2 * Complex.I))
      have heq' : (fun w : ℂ => Complex.exp (-(2 * Complex.I * w))) =
          fun w => Complex.exp (-(2 * Complex.I) * w) := by ext w; congr 1; ring
      rw [heq', show -(2 * Complex.I * w₀) = -(2 * Complex.I) * w₀ by ring]
      exact hlin.cexp
    exact (hasDerivAt_qPochhammerInfRaw hQ h2).comp w₀ hinner
  have hmul := (hd_e.mul (hd_p1.mul hd_p2)).const_mul (-Complex.I * r * P Q Q)
  dsimp only [Pi.mul_apply] at hmul
  convert hmul using 1
  rw [jacobiThetaOneSine_eq_qPochhammer w₀ τ hτ]
  have hs1 : (∑' n : ℕ, Q * Complex.exp (2 * Complex.I * w₀) * Q ^ n /
      (1 - Q * Complex.exp (2 * Complex.I * w₀) * Q ^ n)) =
      Q * Complex.exp (2 * Complex.I * w₀) *
        ∑' n : ℕ, Q ^ n / (1 - Q * Complex.exp (2 * Complex.I * w₀) * Q ^ n) := by
    rw [← tsum_mul_left]
    congr 1; ext n; ring
  have hs2 : (∑' n : ℕ, Complex.exp (-(2 * Complex.I * w₀)) * Q ^ n /
      (1 - Complex.exp (-(2 * Complex.I * w₀)) * Q ^ n)) =
      Complex.exp (-(2 * Complex.I * w₀)) *
        ∑' n : ℕ, Q ^ n / (1 - Complex.exp (-(2 * Complex.I * w₀)) * Q ^ n) := by
    rw [← tsum_mul_left]
    congr 1; ext n; ring
  dsimp only [Q, r] at hs1 hs2 ⊢
  rw [hs1, hs2]
  ring

private lemma jacobiThetaOneSine_mul_eq_det (x y τ : ℂ) (hτ : 0 < τ.im) :
    let r := Complex.exp (Real.pi * Complex.I * τ / 4)
    let Q := Complex.exp (2 * Real.pi * Complex.I * τ)
    let A := fun s : ℂ => Complex.exp (Complex.I * s) *
      θr (Q ^ 2 * Complex.exp (2 * Complex.I * s)) (Complex.exp (-(2 * Complex.I * s)))
    let B := fun d : ℂ =>
      θr (Q * Complex.exp (2 * Complex.I * d)) (Q * Complex.exp (-(2 * Complex.I * d)))
    jacobiThetaOneSine (x + y) τ hτ * jacobiThetaOneSine (x - y) τ hτ =
      -r ^ 2 * (A (2 * x) * B (2 * y) - B (2 * x) * A (2 * y)) := by
  intro r Q A B
  have hQ : ‖Q‖ < 1 := by simpa [Q] using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  let a := -Q * Complex.exp (2 * Complex.I * (x + y))
  let b := -Complex.exp (-(2 * Complex.I * (x + y)))
  let c := -Q * Complex.exp (2 * Complex.I * (x - y))
  let d := -Complex.exp (-(2 * Complex.I * (x - y)))
  have ha0 : a ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hab : a * b = Q := by
    dsimp only [a, b]
    rw [neg_mul, neg_mul_neg, mul_assoc, ← Complex.exp_add]; simp
  have hcd : c * d = Q := by
    dsimp only [c, d]
    rw [neg_mul, neg_mul_neg, mul_assoc, ← Complex.exp_add]; simp
  have hmul := ramanujanTheta_mul_of_mul_eq ha0 (hab ▸ hQ) (hab.trans hcd.symm)
  have hac : a * c = Q ^ 2 * Complex.exp (2 * Complex.I * (2 * x)) := by
    dsimp only [a, c]
    calc
      -Q * Complex.exp (2 * Complex.I * (x + y)) * (-Q * Complex.exp (2 * Complex.I * (x - y)))
        = Q ^ 2 * (Complex.exp (2 * Complex.I * (x + y)) *
            Complex.exp (2 * Complex.I * (x - y))) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; ring
  have hbd : b * d = Complex.exp (-(2 * Complex.I * (2 * x))) := by
    dsimp only [b, d]
    rw [neg_mul_neg, ← Complex.exp_add]; congr 1; ring
  have had : a * d = Q * Complex.exp (2 * Complex.I * (2 * y)) := by
    dsimp only [a, d]
    rw [neg_mul, neg_mul_neg, mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hbc : b * c = Q * Complex.exp (-(2 * Complex.I * (2 * y))) := by
    dsimp only [b, c]
    calc
      -Complex.exp (-(2 * Complex.I * (x + y))) * (-Q * Complex.exp (2 * Complex.I * (x - y)))
        = Q * (Complex.exp (-(2 * Complex.I * (x + y))) *
            Complex.exp (2 * Complex.I * (x - y))) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; ring
  have hca : c / a = Complex.exp (-(2 * Complex.I * (2 * y))) := by
    dsimp only [a, c]
    rw [neg_mul, neg_mul, neg_div_neg_eq, mul_div_mul_left _ _ (Complex.exp_ne_zero _),
      ← Complex.exp_sub]
    congr 1; ring
  have ha2bd : a ^ 2 * b * d = Q ^ 2 * Complex.exp (2 * Complex.I * (2 * y)) := by
    calc
      a ^ 2 * b * d = (a * b) * (a * d) := by ring
      _ = Q ^ 2 * Complex.exp (2 * Complex.I * (2 * y)) := by rw [hab, had]; ring
  have hda : d / a = Q⁻¹ * Complex.exp (-(2 * Complex.I * (2 * x))) := by
    dsimp only [a, d]
    have hQne : Q ≠ 0 := Complex.exp_ne_zero _
    rw [neg_mul, neg_div_neg_eq]
    field_simp [hQne, Complex.exp_ne_zero _]
    rw [← Complex.exp_add]
    congr 1; ring
  have ha2bc : a ^ 2 * b * c = Q ^ 3 * Complex.exp (2 * Complex.I * (2 * x)) := by
    calc
      a ^ 2 * b * c = (a * b) * (a * c) := by ring
      _ = Q ^ 3 * Complex.exp (2 * Complex.I * (2 * x)) := by rw [hab, hac]; ring
  -- Shift θr (d / a) (a² b c) by n ↦ n - 1 to match B (2 * x).
  have hshift : θr (Q⁻¹ * Complex.exp (-(2 * Complex.I * (2 * x))))
      (Q ^ 3 * Complex.exp (2 * Complex.I * (2 * x))) =
      Q⁻¹ * Complex.exp (-(2 * Complex.I * (2 * x))) * B (2 * x) := by
    dsimp only [B]
    rw [ramanujanThetaRaw_symm (Q * Complex.exp (2 * Complex.I * (2 * x)))]
    unfold ramanujanThetaRaw
    rw [← tsum_mul_left]
    have heq_sum := (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun n : ℤ => ramanujanThetaTerm (Q⁻¹ * Complex.exp (-(2 * Complex.I * (2 * x))))
        (Q ^ 3 * Complex.exp (2 * Complex.I * (2 * x))) n)
    rw [← heq_sum]
    refine tsum_congr fun n => ?_
    unfold ramanujanThetaTerm
    set u := ((n + 1) * ((n + 1) + 1) / 2).toNat
    set v := ((n + 1) * ((n + 1) - 1) / 2).toNat
    set u' := (n * (n + 1) / 2).toNat
    set v' := (n * (n - 1) / 2).toNat
    have hu : 2 * (u : ℤ) = (n + 1) * (n + 2) := by
      have hnn : 0 ≤ (n + 1) * (n + 2) := by
        rcases le_or_gt (-1) n with h | h
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      dsimp only [u]
      rw [show (n + 1) + 1 = n + 2 by ring, Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by decide))]
      exact Int.two_mul_ediv_two_of_even
        (by simpa only [show n + 1 + 1 = n + 2 by ring] using Int.even_mul_succ_self (n + 1))
    have hv : 2 * (v : ℤ) = n * (n + 1) := by
      have hnn : 0 ≤ n * (n + 1) := by
        rcases le_or_gt 0 n with h | h
        · exact mul_nonneg h (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
      dsimp only [v]
      rw [show (n + 1) * ((n + 1) - 1) = n * (n + 1) by ring,
        Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by decide))]
      exact Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self n)
    have hu' : 2 * (u' : ℤ) = n * (n + 1) := by
      have hnn : 0 ≤ n * (n + 1) := by
        rcases le_or_gt 0 n with h | h
        · exact mul_nonneg h (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
      dsimp only [u']
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by decide))]
      exact Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self n)
    have hv' : 2 * (v' : ℤ) = n * (n - 1) := by
      have hnn : 0 ≤ n * (n - 1) := by
        rcases le_or_gt n 0 with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
        · exact mul_nonneg h.le (by omega)
      dsimp only [v']
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by decide))]
      exact Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self n)
    have hQne : Q ≠ 0 := Complex.exp_ne_zero _
    have hQexp : (Q⁻¹) ^ u * (Q ^ 3) ^ v = Q⁻¹ * (Q ^ u' * Q ^ v') := by
      rw [← zpow_natCast, inv_zpow', ← pow_mul, ← zpow_natCast, ← zpow_natCast,
        ← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hQne,
        ← zpow_add₀ hQne, ← zpow_add₀ hQne]
      congr 1; push_cast
      have h2 : 2 * (-(u : ℤ) + 3 * (v : ℤ)) = 2 * (-1 + ((u' : ℤ) + (v' : ℤ))) := by
        linear_combination -hu + 3 * hv - hu' - hv'
      omega
    have hEexp : Complex.exp (-(2 * Complex.I * (2 * x))) ^ u *
        Complex.exp (2 * Complex.I * (2 * x)) ^ v =
        Complex.exp (-(2 * Complex.I * (2 * x))) *
          (Complex.exp (-(2 * Complex.I * (2 * x))) ^ u' *
            Complex.exp (2 * Complex.I * (2 * x)) ^ v') := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hlin : -(u : ℂ) + (v : ℂ) = -1 - (u' : ℂ) + (v' : ℂ) := by
        have : -(u : ℤ) + (v : ℤ) = -1 - (u' : ℤ) + (v' : ℤ) := by
          have : 2 * (-(u : ℤ) + (v : ℤ)) = 2 * (-1 - (u' : ℤ) + (v' : ℤ)) := by
            linear_combination -hu + hv + hu' - hv'
          omega
        exact_mod_cast this
      linear_combination 2 * Complex.I * (2 * x) * hlin
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    calc
      (Q⁻¹) ^ u * Complex.exp (-(2 * Complex.I * (2 * x))) ^ u *
          ((Q ^ 3) ^ v * Complex.exp (2 * Complex.I * (2 * x)) ^ v)
        = ((Q⁻¹) ^ u * (Q ^ 3) ^ v) *
            (Complex.exp (-(2 * Complex.I * (2 * x))) ^ u *
              Complex.exp (2 * Complex.I * (2 * x)) ^ v) := by ring
      _ = Q⁻¹ * (Q ^ u' * Q ^ v') *
            (Complex.exp (-(2 * Complex.I * (2 * x))) *
              (Complex.exp (-(2 * Complex.I * (2 * x))) ^ u' *
                Complex.exp (2 * Complex.I * (2 * x)) ^ v')) := by rw [hQexp, hEexp]
      _ = Q⁻¹ * Complex.exp (-(2 * Complex.I * (2 * x))) *
            (Q ^ u' * Complex.exp (-(2 * Complex.I * (2 * x))) ^ u' *
              (Q ^ v' * Complex.exp (2 * Complex.I * (2 * x)) ^ v')) := by ring
  rw [jacobiThetaOneSine_eq_ramanujanTheta (x + y) τ hτ,
    jacobiThetaOneSine_eq_ramanujanTheta (x - y) τ hτ]
  change (-Complex.I * r * Complex.exp (Complex.I * (x + y)) * θr a b) *
    (-Complex.I * r * Complex.exp (Complex.I * (x - y)) * θr c d) = _
  have hmul' : θr a b * θr c d =
      θr (Q ^ 2 * Complex.exp (2 * Complex.I * (2 * x)))
        (Complex.exp (-(2 * Complex.I * (2 * x)))) * B (2 * y) +
      a * θr (Q ^ 2 * Complex.exp (2 * Complex.I * (2 * y)))
        (Complex.exp (-(2 * Complex.I * (2 * y)))) *
        (Q⁻¹ * Complex.exp (-(2 * Complex.I * (2 * x))) * B (2 * x)) := by
    rw [hmul, hac, hbd, had, hbc, hca, ha2bd, hda, ha2bc, hshift, ramanujanThetaRaw_symm
      (Complex.exp (-(2 * Complex.I * (2 * y))))]
    dsimp only [B]; ring
  have hE1 : Complex.exp (Complex.I * (x + y)) * Complex.exp (Complex.I * (x - y)) =
      Complex.exp (Complex.I * (2 * x)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hE2 : Complex.exp (Complex.I * (2 * x)) * a *
      (Q⁻¹ * Complex.exp (-(2 * Complex.I * (2 * x)))) =
      -Complex.exp (Complex.I * (2 * y)) := by
    dsimp only [a]
    have hQne : Q ≠ 0 := Complex.exp_ne_zero _
    calc
      Complex.exp (Complex.I * (2 * x)) * (-Q * Complex.exp (2 * Complex.I * (x + y))) *
          (Q⁻¹ * Complex.exp (-(2 * Complex.I * (2 * x))))
        = -(Q * Q⁻¹) * (Complex.exp (Complex.I * (2 * x)) *
            Complex.exp (2 * Complex.I * (x + y)) *
            Complex.exp (-(2 * Complex.I * (2 * x)))) := by ring
      _ = -1 * Complex.exp (Complex.I * (2 * y)) := by
          rw [mul_inv_cancel₀ hQne, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; ring
      _ = _ := by ring
  calc
    (-Complex.I * r * Complex.exp (Complex.I * (x + y)) * θr a b) *
        (-Complex.I * r * Complex.exp (Complex.I * (x - y)) * θr c d)
      = (-Complex.I) ^ 2 * r ^ 2 *
          (Complex.exp (Complex.I * (x + y)) * Complex.exp (Complex.I * (x - y))) *
          (θr a b * θr c d) := by ring
    _ = -r ^ 2 * (Complex.exp (Complex.I * (2 * x)) * (θr a b * θr c d)) := by
        rw [neg_sq, Complex.I_sq, hE1]; ring
    _ = -r ^ 2 * (A (2 * x) * B (2 * y) - B (2 * x) * A (2 * y)) := by
        rw [hmul']
        dsimp only [A]
        linear_combination -r ^ 2 *
          θr (Q ^ 2 * Complex.exp (2 * Complex.I * (2 * y)))
            (Complex.exp (-(2 * Complex.I * (2 * y)))) * B (2 * x) * hE2

private lemma jacobiThetaOneSine_three_term (z y α β τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaOneSine (z + β) τ hτ * jacobiThetaOneSine (z - β) τ hτ *
        (jacobiThetaOneSine (y + α) τ hτ * jacobiThetaOneSine (y - α) τ hτ) -
      jacobiThetaOneSine (z + α) τ hτ * jacobiThetaOneSine (z - α) τ hτ *
        (jacobiThetaOneSine (y + β) τ hτ * jacobiThetaOneSine (y - β) τ hτ) =
      jacobiThetaOneSine (z + y) τ hτ * jacobiThetaOneSine (z - y) τ hτ *
        (jacobiThetaOneSine (β + α) τ hτ * jacobiThetaOneSine (β - α) τ hτ) := by
  rw [jacobiThetaOneSine_mul_eq_det z β τ hτ, jacobiThetaOneSine_mul_eq_det y α τ hτ,
    jacobiThetaOneSine_mul_eq_det z α τ hτ, jacobiThetaOneSine_mul_eq_det y β τ hτ,
    jacobiThetaOneSine_mul_eq_det z y τ hτ, jacobiThetaOneSine_mul_eq_det β α τ hτ]
  ring

private lemma jacobiThetaOneSine_logDeriv_diff {z α β τ : ℂ} (hτ : 0 < τ.im)
    {dαp dαm dβp dβm : ℂ}
    (hαp : HasDerivAt (fun w => jacobiThetaOneSine w τ hτ) dαp (z + α))
    (hαm : HasDerivAt (fun w => jacobiThetaOneSine w τ hτ) dαm (z - α))
    (hβp : HasDerivAt (fun w => jacobiThetaOneSine w τ hτ) dβp (z + β))
    (hβm : HasDerivAt (fun w => jacobiThetaOneSine w τ hτ) dβm (z - β))
    (h1 : jacobiThetaOneSine (z + α) τ hτ ≠ 0) (h2 : jacobiThetaOneSine (z - α) τ hτ ≠ 0)
    (h3 : jacobiThetaOneSine (z + β) τ hτ ≠ 0)
    (h4 : jacobiThetaOneSine (z - β) τ hτ ≠ 0) :
    dαp / jacobiThetaOneSine (z + α) τ hτ + dαm / jacobiThetaOneSine (z - α) τ hτ -
      dβp / jacobiThetaOneSine (z + β) τ hτ - dβm / jacobiThetaOneSine (z - β) τ hτ =
      -(deriv (fun w => jacobiThetaOneSine w τ hτ) 0 *
        jacobiThetaOneSine (β + α) τ hτ * jacobiThetaOneSine (β - α) τ hτ *
        jacobiThetaOneSine (2 * z) τ hτ) /
        (jacobiThetaOneSine (z + α) τ hτ * jacobiThetaOneSine (z - α) τ hτ *
          jacobiThetaOneSine (z + β) τ hτ * jacobiThetaOneSine (z - β) τ hτ) := by
  let θ := fun w => jacobiThetaOneSine w τ hτ
  have hdL : HasDerivAt (fun y =>
      θ (z + β) * θ (z - β) * (θ (y + α) * θ (y - α)) -
      θ (z + α) * θ (z - α) * (θ (y + β) * θ (y - β)))
      (θ (z + β) * θ (z - β) * (dαp * θ (z - α) + θ (z + α) * dαm) -
      θ (z + α) * θ (z - α) * (dβp * θ (z - β) + θ (z + β) * dβm)) z := by
    have h1' : HasDerivAt (fun y => θ (y + α)) dαp z := by
      simpa only [Function.comp_def, mul_one] using hαp.comp z ((hasDerivAt_id' z).add_const α)
    have h2' : HasDerivAt (fun y => θ (y - α)) dαm z := by
      simpa only [Function.comp_def, mul_one] using hαm.comp z ((hasDerivAt_id' z).sub_const α)
    have h3' : HasDerivAt (fun y => θ (y + β)) dβp z := by
      simpa only [Function.comp_def, mul_one] using hβp.comp z ((hasDerivAt_id' z).add_const β)
    have h4' : HasDerivAt (fun y => θ (y - β)) dβm z := by
      simpa only [Function.comp_def, mul_one] using hβm.comp z ((hasDerivAt_id' z).sub_const β)
    exact ((h1'.mul h2').const_mul (θ (z + β) * θ (z - β))).sub
      ((h3'.mul h4').const_mul (θ (z + α) * θ (z - α)))
  have hd0 : HasDerivAt θ (deriv θ 0) 0 :=
    (hasDerivAt_jacobiThetaOneSine_zero τ hτ).differentiableAt.hasDerivAt
  have hdR : HasDerivAt (fun y =>
      θ (z + y) * θ (z - y) * (θ (β + α) * θ (β - α)))
      (-(deriv θ 0 * θ (β + α) * θ (β - α) * θ (2 * z))) z := by
    -- Since θ(z - y) vanishes at y = z, we only need ContinuousAt (fun y => θ(z + y)) z.
    have hcont : ContinuousAt (fun y => θ (z + y)) z := by
      have hQ : ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < 1 :=
        by simpa using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
      have hcont_P : ∀ (Q : ℂ), ‖Q‖ < 1 → Continuous (fun u => P u Q) := by
        intro Q hQ
        rw [continuous_iff_continuousAt]
        intro u₀
        obtain ⟨M, hM⟩ : ∃ M : ℕ, (‖u₀‖ + 1) * ‖Q‖ ^ M ≤ 1 / 2 := by
          have ht : Filter.Tendsto (fun n : ℕ => (‖u₀‖ + 1) * ‖Q‖ ^ n)
              Filter.atTop (nhds 0) := by
            simpa only [mul_zero] using
              (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ).const_mul (‖u₀‖ + 1)
          exact (ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
        have hM_all : ∀ n : ℕ, (u₀ * Q ^ M) * Q ^ n ≠ 1 := fun n h => by
          have hlt : ‖(u₀ * Q ^ M) * Q ^ n‖ < 1 := by
            rw [norm_mul, norm_mul, norm_pow, norm_pow]
            calc
              ‖u₀‖ * ‖Q‖ ^ M * ‖Q‖ ^ n ≤ (‖u₀‖ + 1) * ‖Q‖ ^ M * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                  (pow_le_one₀ (norm_nonneg Q) hQ.le) (by positivity) (by positivity)
              _ ≤ 1 / 2 := by linarith
              _ < 1 := by norm_num
          simp [h] at hlt
        have htail_c : ContinuousAt (fun u => P (u * Q ^ M) Q) u₀ := by
          have h1' := (hasDerivAt_qPochhammerInfRaw (u₀ := u₀ * Q ^ M) hQ hM_all).comp u₀
            ((hasDerivAt_id u₀).mul_const (Q ^ M))
          exact h1'.continuousAt
        have hfin_c : ContinuousAt (fun u => ∏ i ∈ Finset.range M, (1 - u * Q ^ i)) u₀ := by
          have hc : ∀ K : ℕ,
            Continuous (fun u : ℂ => ∏ i ∈ Finset.range K, (1 - u * Q ^ i)) := by
            intro K
            induction K with
            | zero => simpa using continuous_const
            | succ K ih =>
              have : (fun u : ℂ => ∏ i ∈ Finset.range (K + 1), (1 - u * Q ^ i)) =
                  fun u => (∏ i ∈ Finset.range K, (1 - u * Q ^ i)) * (1 - u * Q ^ K) :=
                funext fun u => Finset.prod_range_succ _ K
              rw [this]
              exact ih.mul (continuous_const.sub (continuous_id.mul continuous_const))
          exact (hc M).continuousAt
        have heq : (fun u => P u Q) =
            fun u => (∏ i ∈ Finset.range M, (1 - u * Q ^ i)) * P (u * Q ^ M) Q :=
          funext fun u => poch_split_at u Q hQ M
        rw [heq]
        exact ContinuousAt.mul hfin_c htail_c
      have hθ_cont : Continuous θ := by
        have heq : θ = fun w => -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4) *
            Complex.exp (Complex.I * w) *
            (P (Complex.exp (2 * Real.pi * Complex.I * τ))
              (Complex.exp (2 * Real.pi * Complex.I * τ)) *
             P (Complex.exp (2 * Real.pi * Complex.I * τ) * Complex.exp (2 * Complex.I * w))
              (Complex.exp (2 * Real.pi * Complex.I * τ)) *
             P (Complex.exp (-(2 * Complex.I * w)))
              (Complex.exp (2 * Real.pi * Complex.I * τ))) :=
          funext fun w => jacobiThetaOneSine_eq_qPochhammer w τ hτ
        rw [heq]
        fun_prop (disch := exact hQ)
      exact (hθ_cont.comp (continuous_const.add continuous_id)).continuousAt
    have hsub : HasDerivAt (fun y => θ (z - y)) (-deriv θ 0) z := by
      have h1' : HasDerivAt (fun y : ℂ => z - y) (-1) z := by
        simpa using (hasDerivAt_id' z).const_sub z
      have h2' := HasDerivAt.comp z (sub_self z ▸ hd0) h1'
      simpa only [Function.comp_def, sub_self, mul_neg, mul_one] using h2'
    -- Since θ (z - z) = 0, the derivative of f(y) * g(y) at z when g(z) = 0 is f(z) * g'(z).
    have hprod : HasDerivAt (fun y => θ (z + y) * θ (z - y)) (θ (z + z) * (-deriv θ 0)) z := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : θ 0 = 0 := jacobiThetaOneSine_zero τ hτ
      have hslope : Filter.Tendsto (fun t : ℂ => t⁻¹ • (θ (z - (z + t)) - θ (z - z)))
          (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (-deriv θ 0)) :=
        hasDerivAt_iff_tendsto_slope_zero.mp hsub
      have hcont' : Filter.Tendsto (fun t : ℂ => θ (z + (z + t)))
          (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (θ (z + z))) := by
        have h1' : Filter.Tendsto (fun t : ℂ => z + t)
            (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds z) := by
          have hc : ContinuousAt (fun t : ℂ => z + t) 0 :=
            (continuous_const.add continuous_id).continuousAt
          rw [ContinuousAt, add_zero] at hc
          exact tendsto_nhdsWithin_of_tendsto_nhds hc
        exact hcont.tendsto.comp h1'
      have hmul' := Filter.Tendsto.mul hcont' hslope
      refine hmul'.congr fun t => ?_
      simp only [sub_self, h0, sub_zero, mul_zero, smul_eq_mul]
      ring
    convert hprod.mul_const (θ (β + α) * θ (β - α)) using 1
    rw [two_mul]; ring
  have heq_fn : (fun y => θ (z + β) * θ (z - β) * (θ (y + α) * θ (y - α)) -
      θ (z + α) * θ (z - α) * (θ (y + β) * θ (y - β))) =
      fun y => θ (z + y) * θ (z - y) * (θ (β + α) * θ (β - α)) :=
    funext fun y => jacobiThetaOneSine_three_term z y α β τ hτ
  have hderiv_eq : θ (z + β) * θ (z - β) * (dαp * θ (z - α) + θ (z + α) * dαm) -
      θ (z + α) * θ (z - α) * (dβp * θ (z - β) + θ (z + β) * dβm) =
      -(deriv θ 0 * θ (β + α) * θ (β - α) * θ (2 * z)) :=
    (heq_fn ▸ hdL).unique hdR
  have h1' : θ (z + α) ≠ 0 := h1
  have h2' : θ (z - α) ≠ 0 := h2
  have h3' : θ (z + β) ≠ 0 := h3
  have h4' : θ (z - β) ≠ 0 := h4
  change dαp / θ (z + α) + dαm / θ (z - α) - dβp / θ (z + β) - dβm / θ (z - β) =
    -(deriv θ 0 * θ (β + α) * θ (β - α) * θ (2 * z)) /
      (θ (z + α) * θ (z - α) * θ (z + β) * θ (z - β))
  field_simp [h1', h2', h3', h4']
  rw [mul_comm z 2]
  linear_combination hderiv_eq

/-! ### Lambert series = logarithmic derivative sum -> Master Theorem 4 -/

private lemma lambert_eq_sum_geom {x Q : ℂ} (hx : ‖x‖ < 1) (hQ : ‖Q‖ < 1) :
    (∑' n : ℕ, x ^ (n + 1) / (1 - Q ^ (n + 1))) =
      ∑' m : ℕ, x * Q ^ m / (1 - x * Q ^ m) := by
  have hnorm_sum :
      Summable (fun p : ℕ × ℕ => ‖x ^ (p.1 + 1) * Q ^ ((p.1 + 1) * p.2)‖) := by
    have h1 : Summable (fun n : ℕ => ‖x‖ ^ (n + 1) / (1 - ‖Q‖)) :=
      (((summable_geometric_of_lt_one (norm_nonneg x) hx).comp_injective
        Nat.succ_injective).div_const (1 - ‖Q‖))
    have hsub : ∀ n : ℕ, Summable (fun m : ℕ => ‖x ^ (n + 1) * Q ^ ((n + 1) * m)‖) := by
      intro n
      have hQn : ‖Q ^ (n + 1)‖ < 1 := norm_pow_lt hQ (Nat.succ_ne_zero n)
      have := (summable_geometric_of_lt_one (norm_nonneg (Q ^ (n + 1))) hQn).mul_left
        ‖x ^ (n + 1)‖
      exact this.congr fun m => by simp only [norm_mul, norm_pow, pow_mul]
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨hsub, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun n => ?_) h1
    have hQn : ‖Q ^ (n + 1)‖ < 1 := norm_pow_lt hQ (Nat.succ_ne_zero n)
    have hts : (∑' m : ℕ, ‖x ^ (n + 1) * Q ^ ((n + 1) * m)‖) =
        ‖x‖ ^ (n + 1) / (1 - ‖Q‖ ^ (n + 1)) := by
      have : (fun m : ℕ => ‖x ^ (n + 1) * Q ^ ((n + 1) * m)‖) =
          fun m : ℕ => ‖x‖ ^ (n + 1) * (‖Q‖ ^ (n + 1)) ^ m := by
        ext m; rw [norm_mul, norm_pow, norm_pow, pow_mul]
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
        (by rwa [← norm_pow]), div_eq_mul_inv]
    rw [hts]
    refine div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg x) _) (by linarith) ?_
    have : ‖Q‖ ^ (n + 1) ≤ ‖Q‖ := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg Q) (pow_le_one₀ (norm_nonneg Q) hQ.le)
    linarith
  have hs := hnorm_sum.of_norm
  have h1 : (∑' n : ℕ, x ^ (n + 1) / (1 - Q ^ (n + 1))) =
      ∑' n : ℕ, ∑' m : ℕ, x ^ (n + 1) * Q ^ ((n + 1) * m) := by
    refine tsum_congr fun n => ?_
    have hQn : ‖Q ^ (n + 1)‖ < 1 := norm_pow_lt hQ (Nat.succ_ne_zero n)
    have hgeom := tsum_geometric_of_norm_lt_one hQn
    rw [div_eq_mul_inv, ← hgeom, ← tsum_mul_left]
    refine tsum_congr fun m => by rw [pow_mul]
  have h2 : (∑' m : ℕ, x * Q ^ m / (1 - x * Q ^ m)) =
      ∑' m : ℕ, ∑' n : ℕ, x ^ (n + 1) * Q ^ ((n + 1) * m) := by
    refine tsum_congr fun m => ?_
    have hxQm : ‖x * Q ^ m‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg x)
        (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans_lt hx
    have hgeom := tsum_geometric_of_norm_lt_one hxQm
    rw [div_eq_mul_inv, ← hgeom, ← tsum_mul_left]
    refine tsum_congr fun n => by
      rw [mul_pow, ← pow_mul, pow_succ', mul_comm m n]
      ring
  rw [h1, h2]
  have hs' : Summable (fun p : ℕ × ℕ => x ^ (p.2 + 1) * Q ^ ((p.2 + 1) * p.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  rw [← hs.tsum_prod, ← hs'.tsum_prod]
  exact ((Equiv.prodComm ℕ ℕ).tsum_eq
    (fun p : ℕ × ℕ => x ^ (p.1 + 1) * Q ^ ((p.1 + 1) * p.2))).symm

private lemma lambert_sine_eq_logDeriv_pair {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : |z.im| < Real.pi * τ.im) {a : ℕ} (ha1 : 1 ≤ a) (ha15 : a ≤ 15) :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
    let θ : ℂ → ℂ := fun w => jacobiThetaOneSine w (16 * τ) (by simp [hτ])
    let α : ℂ := (a : ℂ) * (Real.pi * τ)
    (∑' n : ℕ, (q ^ (a * (n + 1)) + q ^ ((16 - a) * (n + 1))) / (1 - q ^ (16 * (n + 1))) *
        Complex.sin (2 * ((n : ℂ) + 1) * z)) =
      (deriv θ (z + α) / θ (z + α) + deriv θ (z - α) / θ (z - α)) / 4 := by
  intro q θ α
  have hτ16 : 0 < (16 * τ).im := by simp [hτ]
  set Q := Complex.exp (2 * Real.pi * Complex.I * (16 * τ))
  have hQ_eq : Q = q ^ 16 := by
    dsimp only [Q, q]
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hQ_norm : ‖Q‖ < 1 := by
    simpa [Q] using norm_exp_pi_I_mul_lt hτ16 (c := 2) zero_lt_two
  have hα_im : α.im = (a : ℝ) * (Real.pi * τ.im) := by
    dsimp only [α]
    simp [Complex.mul_im]
  have h16_im : Real.pi * (16 * τ).im = 16 * (Real.pi * τ.im) := by simp; ring
  have hza_pos : 0 < (z + α).im := by
    rw [Complex.add_im, hα_im]
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hpiτ : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
    have := neg_lt_of_abs_lt hz
    nlinarith
  have hza_lt : (z + α).im < Real.pi * (16 * τ).im := by
    rw [Complex.add_im, hα_im, h16_im]
    have haR : (a : ℝ) ≤ 15 := by exact_mod_cast ha15
    have hpiτ : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
    have := lt_of_abs_lt hz
    nlinarith
  have haz_pos : 0 < (α - z).im := by
    rw [Complex.sub_im, hα_im]
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hpiτ : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
    have := lt_of_abs_lt hz
    nlinarith
  have haz_lt : (α - z).im < Real.pi * (16 * τ).im := by
    rw [Complex.sub_im, hα_im, h16_im]
    have haR : (a : ℝ) ≤ 15 := by exact_mod_cast ha15
    have hpiτ : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
    have := neg_lt_of_abs_lt hz
    nlinarith
  -- Compute logDeriv θ at any w with 0 < w.im < π * (16 * τ).im.
  have hlogd : ∀ w : ℂ, 0 < w.im → w.im < Real.pi * (16 * τ).im →
      deriv θ w / θ w = -Complex.I - 2 * Complex.I *
        (∑' n : ℕ, (Complex.exp (2 * Complex.I * w) ^ (n + 1) -
          (Q * Complex.exp (-(2 * Complex.I * w))) ^ (n + 1)) / (1 - Q ^ (n + 1))) := by
    intro w hw1 hw2
    have hne : θ w ≠ 0 := jacobiThetaOneSine_ne_zero_of_strip hτ16 hw1 hw2
    have hx : ‖Complex.exp (2 * Complex.I * w)‖ < 1 := by
      rw [Complex.norm_exp]
      have hre : (2 * Complex.I * w).re = -(2 * w.im) := by simp [mul_assoc]
      rw [hre, Real.exp_lt_one_iff]; linarith
    have hy : ‖Q * Complex.exp (-(2 * Complex.I * w))‖ < 1 := by
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (2 * Real.pi * Complex.I * (16 * τ)).re = -(2 * Real.pi * (16 * τ).im) := by
        simp [mul_assoc]
      have hre2 : (-(2 * Complex.I * w)).re = 2 * w.im := by simp [mul_assoc]
      rw [hre1, hre2, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
    have h1 : ∀ n : ℕ, Q * Complex.exp (2 * Complex.I * w) * Q ^ n ≠ 1 := fun n h => by
      have hlt : ‖Q * Complex.exp (2 * Complex.I * w) * Q ^ n‖ < 1 := by
        rw [norm_mul, norm_mul, norm_pow]
        calc
          ‖Q‖ * ‖Complex.exp (2 * Complex.I * w)‖ * ‖Q‖ ^ n ≤
              ‖Q‖ * ‖Complex.exp (2 * Complex.I * w)‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg Q) hQ_norm.le) (by positivity)
          _ < 1 := by
            have : ‖Q‖ * ‖Complex.exp (2 * Complex.I * w)‖ < 1 * 1 :=
              mul_lt_mul'' hQ_norm hx (norm_nonneg _) (norm_nonneg _)
            linarith
      simp [h] at hlt
    have h2 : ∀ n : ℕ, Complex.exp (-(2 * Complex.I * w)) * Q ^ n ≠ 1 := fun n h => by
      rcases n with _ | n
      · simp only [pow_zero, mul_one] at h
        have hgt : 1 < ‖Complex.exp (-(2 * Complex.I * w))‖ := by
          rw [Complex.norm_exp]
          have hre : (-(2 * Complex.I * w)).re = 2 * w.im := by simp [mul_assoc]
          rw [hre, Real.one_lt_exp_iff]; linarith
        simp [h] at hgt
      · have hlt : ‖Complex.exp (-(2 * Complex.I * w)) * Q ^ (n + 1)‖ < 1 := by
          rw [pow_succ', ← mul_assoc, mul_comm (Complex.exp _) Q, norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg Q) hQ_norm.le)).trans_lt hy
        simp [h] at hlt
    have hd := hasDerivAt_jacobiThetaOneSine hτ16 h1 h2
    rw [hd.deriv, mul_div_cancel_left₀ _ hne]
    -- Split the n = 0 term from the first sum!
    have hs_pos : Summable (fun m : ℕ =>
        Complex.exp (-(2 * Complex.I * w)) * Q ^ m /
          (1 - Complex.exp (-(2 * Complex.I * w)) * Q ^ m)) := by
      have := (summable_poch_logDeriv (u := Complex.exp (-(2 * Complex.I * w))) hQ_norm).mul_left
        (Complex.exp (-(2 * Complex.I * w)))
      exact this.congr fun m => by ring
    have hsplit0 := hs_pos.tsum_eq_zero_add
    have hterm0 : Complex.exp (-(2 * Complex.I * w)) * Q ^ 0 /
        (1 - Complex.exp (-(2 * Complex.I * w)) * Q ^ 0) =
        -1 - Complex.exp (2 * Complex.I * w) / (1 - Complex.exp (2 * Complex.I * w)) := by
      have he1 : Complex.exp (2 * Complex.I * w) ≠ 1 := fun h => by simp [h] at hx
      have he2 : Complex.exp (-(2 * Complex.I * w)) = (Complex.exp (2 * Complex.I * w))⁻¹ :=
        Complex.exp_neg _
      rw [pow_zero, mul_one, he2]
      field_simp [Complex.exp_ne_zero _, sub_ne_zero.mpr he1.symm,
        sub_ne_zero.mpr (inv_ne_one.mpr he1).symm]
      ring
    have hshift1 : (∑' m : ℕ, Complex.exp (-(2 * Complex.I * w)) * Q ^ (m + 1) /
        (1 - Complex.exp (-(2 * Complex.I * w)) * Q ^ (m + 1))) =
        ∑' n : ℕ, (Q * Complex.exp (-(2 * Complex.I * w))) ^ (n + 1) / (1 - Q ^ (n + 1)) := by
      rw [lambert_eq_sum_geom hy hQ_norm]
      refine tsum_congr fun m => by rw [pow_succ']; ring
    have hcomb_x : Complex.exp (2 * Complex.I * w) / (1 - Complex.exp (2 * Complex.I * w)) +
        (∑' m : ℕ, Q * Complex.exp (2 * Complex.I * w) * Q ^ m /
          (1 - Q * Complex.exp (2 * Complex.I * w) * Q ^ m)) =
        ∑' n : ℕ, Complex.exp (2 * Complex.I * w) ^ (n + 1) / (1 - Q ^ (n + 1)) := by
      rw [lambert_eq_sum_geom hx hQ_norm]
      have hsx : Summable (fun m : ℕ => Complex.exp (2 * Complex.I * w) * Q ^ m /
          (1 - Complex.exp (2 * Complex.I * w) * Q ^ m)) :=
        ((summable_poch_logDeriv (u := Complex.exp (2 * Complex.I * w)) hQ_norm).mul_left
          (Complex.exp (2 * Complex.I * w))).congr fun m => by ring
      rw [hsx.tsum_eq_zero_add]
      simp only [pow_zero, mul_one]
      refine congrArg (Complex.exp (2 * Complex.I * w) / (1 - Complex.exp (2 * Complex.I * w)) + ·)
        (tsum_congr fun m => ?_)
      rw [pow_succ']
      ring
    have hs_lam1 : Summable (fun n : ℕ => Complex.exp (2 * Complex.I * w) ^ (n + 1) /
        (1 - Q ^ (n + 1))) := by
      refine Summable.of_norm_bounded
        (g := fun n : ℕ => ‖Complex.exp (2 * Complex.I * w)‖ ^ (n + 1) / (1 - ‖Q‖))
        (((summable_geometric_of_lt_one (norm_nonneg _) hx).comp_injective
          Nat.succ_injective).div_const _) fun n => ?_
      rw [norm_div, norm_pow]
      have hden : 1 - ‖Q‖ ≤ ‖1 - Q ^ (n + 1)‖ := by
        have h1' := norm_sub_norm_le (1 : ℂ) (Q ^ (n + 1))
        rw [norm_one, norm_pow] at h1'
        have h2' : ‖Q‖ ^ (n + 1) ≤ ‖Q‖ := by
          rw [pow_succ']
          exact mul_le_of_le_one_right (norm_nonneg Q) (pow_le_one₀ (norm_nonneg Q) hQ_norm.le)
        linarith
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) hden
    have hs_lam2 : Summable (fun n : ℕ => (Q * Complex.exp (-(2 * Complex.I * w))) ^ (n + 1) /
        (1 - Q ^ (n + 1))) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ =>
          ‖Q * Complex.exp (-(2 * Complex.I * w))‖ ^ (n + 1) / (1 - ‖Q‖))
        (((summable_geometric_of_lt_one (norm_nonneg _) hy).comp_injective
          Nat.succ_injective).div_const _) fun n => ?_
      rw [norm_div, norm_pow]
      have hden : 1 - ‖Q‖ ≤ ‖1 - Q ^ (n + 1)‖ := by
        have h1' := norm_sub_norm_le (1 : ℂ) (Q ^ (n + 1))
        rw [norm_one, norm_pow] at h1'
        have h2' : ‖Q‖ ^ (n + 1) ≤ ‖Q‖ := by
          rw [pow_succ']
          exact mul_le_of_le_one_right (norm_nonneg Q) (pow_le_one₀ (norm_nonneg Q) hQ_norm.le)
        linarith
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) hden
    have hsub_lam : (∑' n : ℕ, (Complex.exp (2 * Complex.I * w) ^ (n + 1) -
          (Q * Complex.exp (-(2 * Complex.I * w))) ^ (n + 1)) / (1 - Q ^ (n + 1))) =
        (∑' n : ℕ, Complex.exp (2 * Complex.I * w) ^ (n + 1) / (1 - Q ^ (n + 1))) -
        (∑' n : ℕ, (Q * Complex.exp (-(2 * Complex.I * w))) ^ (n + 1) / (1 - Q ^ (n + 1))) := by
      rw [← hs_lam1.tsum_sub hs_lam2]
      refine tsum_congr fun n => by ring
    rw [hsplit0, hterm0, hshift1, hsub_lam, ← hcomb_x]
    ring
  -- Also note deriv θ (z - α) / θ (z - α) = -(deriv θ (α - z) / θ (α - z)) since θ is odd!
  have hodd_logd : deriv θ (z - α) / θ (z - α) = -(deriv θ (α - z) / θ (α - z)) := by
    have hneg_fn : θ (z - α) = -θ (α - z) := by
      rw [show z - α = -(α - z) by ring]
      exact jacobiThetaOneSine_neg (α - z) (16 * τ) hτ16
    have hd_eq : deriv θ (z - α) = deriv θ (α - z) := by
      have hfn : (fun w => θ (-w)) = fun w => -θ w :=
        funext fun w => jacobiThetaOneSine_neg w (16 * τ) hτ16
      have h1' : deriv (fun w => θ (-w)) (α - z) = -deriv θ (-(α - z)) := by
        simp [deriv_comp_neg]
      have h2' : deriv (fun w => -θ w) (α - z) = -deriv θ (α - z) := by
        simp
      rw [hfn] at h1'
      rw [show z - α = -(α - z) by ring]
      linear_combination -(h1'.symm.trans h2')
    rw [hneg_fn, hd_eq, div_neg]
  rw [hodd_logd, hlogd (z + α) hza_pos hza_lt, hlogd (α - z) haz_pos haz_lt]
  -- Now simplify the difference of the two Lambert series!
  have he_p : Complex.exp (2 * Complex.I * (z + α)) =
      q ^ a * Complex.exp (2 * Complex.I * z) := by
    dsimp only [q, α]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
  have he_m : Complex.exp (2 * Complex.I * (α - z)) =
      q ^ a * Complex.exp (-(2 * Complex.I * z)) := by
    dsimp only [q, α]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
  have he_Qp : Q * Complex.exp (-(2 * Complex.I * (z + α))) =
      q ^ (16 - a) * Complex.exp (-(2 * Complex.I * z)) := by
    dsimp only [Q, q, α]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have ha16 : ((16 - a : ℕ) : ℂ) = 16 - (a : ℂ) := by
      rw [Nat.cast_sub (by omega : a ≤ 16)]; norm_num
    rw [ha16]; ring
  have he_Qm : Q * Complex.exp (-(2 * Complex.I * (α - z))) =
      q ^ (16 - a) * Complex.exp (2 * Complex.I * z) := by
    dsimp only [Q, q, α]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have ha16 : ((16 - a : ℕ) : ℂ) = 16 - (a : ℂ) := by
      rw [Nat.cast_sub (by omega : a ≤ 16)]; norm_num
    rw [ha16]; ring
  have hterm_summable : ∀ c : ℂ, ‖c‖ < 1 →
      Summable (fun n : ℕ => c ^ (n + 1) / (1 - Q ^ (n + 1))) := by
    intro c hc
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖c‖ ^ (n + 1) / (1 - ‖Q‖))
      (((summable_geometric_of_lt_one (norm_nonneg _) hc).comp_injective
        Nat.succ_injective).div_const _) fun n => ?_
    rw [norm_div, norm_pow]
    have hden : 1 - ‖Q‖ ≤ ‖1 - Q ^ (n + 1)‖ := by
      have h1' := norm_sub_norm_le (1 : ℂ) (Q ^ (n + 1))
      rw [norm_one, norm_pow] at h1'
      have h2' : ‖Q‖ ^ (n + 1) ≤ ‖Q‖ := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (norm_nonneg Q) (pow_le_one₀ (norm_nonneg Q) hQ_norm.le)
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) hden
  have hnorm_ep : ‖Complex.exp (2 * Complex.I * (z + α))‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * Complex.I * (z + α)).re = -(2 * (z + α).im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_lt_one_iff]; linarith
  have hnorm_em : ‖Complex.exp (2 * Complex.I * (α - z))‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * Complex.I * (α - z)).re = -(2 * (α - z).im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_lt_one_iff]; linarith
  have hnorm_Qp : ‖Q * Complex.exp (-(2 * Complex.I * (z + α)))‖ < 1 := by
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (2 * Real.pi * Complex.I * (16 * τ)).re = -(2 * Real.pi * (16 * τ).im) := by
      simp [Complex.mul_re, Complex.mul_im]
    have hre2 : (-(2 * Complex.I * (z + α))).re = 2 * (z + α).im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre1, hre2, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
  have hnorm_Qm : ‖Q * Complex.exp (-(2 * Complex.I * (α - z)))‖ < 1 := by
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (2 * Real.pi * Complex.I * (16 * τ)).re = -(2 * Real.pi * (16 * τ).im) := by
      simp [Complex.mul_re, Complex.mul_im]
    have hre2 : (-(2 * Complex.I * (α - z))).re = 2 * (α - z).im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre1, hre2, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
  have hsA : Summable (fun n : ℕ =>
      (Complex.exp (2 * Complex.I * (z + α)) ^ (n + 1) -
        (Q * Complex.exp (-(2 * Complex.I * (z + α)))) ^ (n + 1)) / (1 - Q ^ (n + 1))) := by
    have := (hterm_summable _ hnorm_ep).sub (hterm_summable _ hnorm_Qp)
    exact this.congr fun n => by ring
  have hsB : Summable (fun n : ℕ =>
      (Complex.exp (2 * Complex.I * (α - z)) ^ (n + 1) -
        (Q * Complex.exp (-(2 * Complex.I * (α - z)))) ^ (n + 1)) / (1 - Q ^ (n + 1))) := by
    have := (hterm_summable _ hnorm_em).sub (hterm_summable _ hnorm_Qm)
    exact this.congr fun n => by ring
  have hcomb : (-Complex.I - 2 * Complex.I * ∑' n : ℕ,
        (Complex.exp (2 * Complex.I * (z + α)) ^ (n + 1) -
          (Q * Complex.exp (-(2 * Complex.I * (z + α)))) ^ (n + 1)) / (1 - Q ^ (n + 1)) +
      -(-Complex.I - 2 * Complex.I * ∑' n : ℕ,
        (Complex.exp (2 * Complex.I * (α - z)) ^ (n + 1) -
          (Q * Complex.exp (-(2 * Complex.I * (α - z)))) ^ (n + 1)) / (1 - Q ^ (n + 1)))) / 4 =
      ∑' n : ℕ, (-Complex.I / 2) *
        (((Complex.exp (2 * Complex.I * (z + α)) ^ (n + 1) -
            (Q * Complex.exp (-(2 * Complex.I * (z + α)))) ^ (n + 1)) / (1 - Q ^ (n + 1))) -
         ((Complex.exp (2 * Complex.I * (α - z)) ^ (n + 1) -
            (Q * Complex.exp (-(2 * Complex.I * (α - z)))) ^ (n + 1)) / (1 - Q ^ (n + 1)))) := by
    rw [tsum_mul_left, hsA.tsum_sub hsB]
    ring
  rw [hcomb]
  refine tsum_congr fun n => ?_
  rw [he_p, he_m, he_Qp, he_Qm, hQ_eq, ← pow_mul, mul_pow, mul_pow, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul]
  have hsin : Complex.sin (2 * ((n : ℂ) + 1) * z) =
      (-Complex.I / 2) * (Complex.exp (2 * Complex.I * z) ^ (n + 1) -
        Complex.exp (-(2 * Complex.I * z)) ^ (n + 1)) := by
    rw [Complex.sin, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have he1 : (2 * ((n : ℂ) + 1) * z) * Complex.I =
        ((n + 1 : ℕ) : ℂ) * (2 * Complex.I * z) := by push_cast; ring
    have he2 : -(2 * ((n : ℂ) + 1) * z) * Complex.I =
        ((n + 1 : ℕ) : ℂ) * -(2 * Complex.I * z) := by push_cast; ring
    rw [he1, he2]; ring
  rw [hsin]
  ring

end ramanujanOrderSixteen_aux

open ramanujanOrderSixteen_aux

/-- **Sine Lambert series of order sixteen as quotients of theta functions.** Let $\tau$ and $z$
be complex numbers with $\operatorname{Im} \tau > 0$ and
$|\operatorname{Im} z| < \pi \operatorname{Im} \tau$, let $q = e^{2 \pi i \tau}$, write
$\theta(w) = \theta_1(w \mid 16\tau)$ for the Jacobi theta function $\theta_1$, and let $\theta'$
be the derivative of $\theta$. Then
$$\sum_{n \ge 1} \frac{q^n - q^{7n} - q^{9n} + q^{15n}}{1 - q^{16n}} \sin 2nz =
\frac{-\theta'(0) \theta(8\pi\tau) \theta(6\pi\tau) \theta(2z)}
{4 \theta(z + \pi\tau) \theta(z - \pi\tau) \theta(z + 7\pi\tau) \theta(z - 7\pi\tau)}$$
and
$$\sum_{n \ge 1} \frac{q^{3n} - q^{5n} - q^{11n} + q^{13n}}{1 - q^{16n}} \sin 2nz =
\frac{-\theta'(0) \theta(2\pi\tau) \theta(8\pi\tau) \theta(2z)}
{4 \theta(z + 3\pi\tau) \theta(z - 3\pi\tau) \theta(z + 5\pi\tau) \theta(z - 5\pi\tau)}.$$

Under these hypotheses the series converge and the denominators do not vanish.

Source: A. Vanitha, Nasser Abdo Saeed Bulkhali, and M. P. Chaudhary, *On a Ramanujan’s
Continued Fraction of Order Sixteen and New Eisenstein Series Identities*, INTEGERS 25 (2025),
Article A16, Lemma 2 of Section 5, Equations (59)-(60) (`integers-2025-A16-lem-2`). -/
public theorem lambert_order_sixteen_sine_eq_jacobiThetaOne (τ z : ℂ) (hτ : 0 < τ.im)
    (hz : |z.im| < Real.pi * τ.im) :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
    let θ : ℂ → ℂ := fun w => jacobiThetaOneSine w (16 * τ) (by simp [hτ])
    let πτ : ℂ := Real.pi * τ
    (∑' n : ℕ, (q ^ (n + 1) - q ^ (7 * (n + 1)) - q ^ (9 * (n + 1)) + q ^ (15 * (n + 1))) /
        (1 - q ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * z)) =
      -(deriv θ 0 * θ (8 * πτ) * θ (6 * πτ) * θ (2 * z)) /
        (4 * θ (z + πτ) * θ (z - πτ) * θ (z + 7 * πτ) * θ (z - 7 * πτ)) ∧
    (∑' n : ℕ, (q ^ (3 * (n + 1)) - q ^ (5 * (n + 1)) - q ^ (11 * (n + 1)) +
          q ^ (13 * (n + 1))) / (1 - q ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * z)) =
      -(deriv θ 0 * θ (2 * πτ) * θ (8 * πτ) * θ (2 * z)) /
        (4 * θ (z + 3 * πτ) * θ (z - 3 * πτ) * θ (z + 5 * πτ) * θ (z - 5 * πτ)) := by
  intro q θ πτ
  have hτ16 : 0 < (16 * τ).im := by simp [hτ]
  set Q := Complex.exp (2 * Real.pi * Complex.I * (16 * τ))
  have hQ_eq : Q = q ^ 16 := by
    dsimp only [Q, q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hQ_norm : ‖Q‖ < 1 := by
    simpa [Q] using norm_exp_pi_I_mul_lt hτ16 (c := 2) zero_lt_two
  -- Common helper for any pair (a, b) with 1 ≤ a < b ≤ 7 and a + b = 8.
  have hmaster : ∀ (a b : ℕ), 1 ≤ a → a < b → b ≤ 7 → a + b = 8 →
      (∑' n : ℕ, (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
          q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
          (1 - q ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * z)) =
        -(deriv θ 0 * θ (((b : ℂ) + (a : ℂ)) * πτ) *
          θ (((b : ℂ) - (a : ℂ)) * πτ) * θ (2 * z)) /
          (4 * θ (z + (a : ℂ) * πτ) * θ (z - (a : ℂ) * πτ) *
            θ (z + (b : ℂ) * πτ) * θ (z - (b : ℂ) * πτ)) := by
    intro a b ha1 hab hb7 hab8
    have hla := lambert_sine_eq_logDeriv_pair (a := a) hτ hz ha1 (by omega)
    have hlb := lambert_sine_eq_logDeriv_pair (a := b) hτ hz (by omega) (by omega)
    dsimp only at hla hlb
    -- Summability of each pair series.
    have hs_pair : ∀ c : ℕ, 1 ≤ c → c ≤ 15 →
        Summable (fun n : ℕ => (q ^ (c * (n + 1)) + q ^ ((16 - c) * (n + 1))) /
          (1 - q ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * z)) := by
      intro c hc1 hc15
      have hρ : ‖q‖ * Real.exp (2 * |z.im|) < 1 := by
        dsimp only [q]
        rw [Complex.norm_exp]
        have hre : (2 * Real.pi * Complex.I * τ).re = -(2 * Real.pi * τ.im) := by simp [mul_assoc]
        rw [hre, ← Real.exp_add, Real.exp_lt_one_iff]
        linarith
      set ρ := ‖q‖ * Real.exp (2 * |z.im|)
      have hsin_le : ∀ n : ℕ, ‖Complex.sin (2 * ((n : ℂ) + 1) * z)‖ ≤
          Real.exp (2 * |z.im|) ^ (n + 1) := by
        intro n
        rw [Complex.sin, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        have h1 : ‖Complex.exp (-(2 * ((n : ℂ) + 1) * z) * Complex.I)‖ ≤
            Real.exp (2 * |z.im|) ^ (n + 1) := by
          rw [Complex.norm_exp, ← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hre : (-(2 * ((n : ℂ) + 1) * z) * Complex.I).re =
              2 * ((n : ℝ) + 1) * z.im := by
            simp [mul_assoc]
          rw [hre]; push_cast
          have := le_abs_self z.im
          nlinarith
        have h2 : ‖Complex.exp ((2 * ((n : ℂ) + 1) * z) * Complex.I)‖ ≤
            Real.exp (2 * |z.im|) ^ (n + 1) := by
          rw [Complex.norm_exp, ← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hre : ((2 * ((n : ℂ) + 1) * z) * Complex.I).re =
              -(2 * ((n : ℝ) + 1) * z.im) := by
            simp [mul_assoc]
          rw [hre]; push_cast
          have := neg_le_abs z.im
          nlinarith
        have htri := norm_sub_le (Complex.exp (-(2 * ((n : ℂ) + 1) * z) * Complex.I))
          (Complex.exp ((2 * ((n : ℂ) + 1) * z) * Complex.I))
        linarith
      refine Summable.of_norm_bounded (g := fun n : ℕ => 2 * ρ ^ (n + 1) / (1 - ‖Q‖))
        ((((summable_geometric_of_lt_one (by positivity) hρ).comp_injective
          Nat.succ_injective).mul_left 2).div_const _) fun n => ?_
      have hq_norm : ‖q‖ < 1 := by
        dsimp only [q]
        simpa using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
      have hden : 1 - ‖Q‖ ≤ ‖1 - q ^ (16 * (n + 1))‖ := by
        rw [pow_mul, ← hQ_eq]
        have h1' := norm_sub_norm_le (1 : ℂ) (Q ^ (n + 1))
        rw [norm_one, norm_pow] at h1'
        have h2' : ‖Q‖ ^ (n + 1) ≤ ‖Q‖ := by
          rw [pow_succ']
          exact mul_le_of_le_one_right (norm_nonneg Q) (pow_le_one₀ (norm_nonneg Q) hQ_norm.le)
        linarith
      have hnum : ‖q ^ (c * (n + 1)) + q ^ ((16 - c) * (n + 1))‖ ≤ 2 * ‖q‖ ^ (n + 1) := by
        have h1' : ‖q ^ (c * (n + 1))‖ ≤ ‖q‖ ^ (n + 1) := by
          rw [norm_pow]
          exact pow_le_pow_of_le_one (norm_nonneg q) hq_norm.le (Nat.le_mul_of_pos_left _ hc1)
        have h2' : ‖q ^ ((16 - c) * (n + 1))‖ ≤ ‖q‖ ^ (n + 1) := by
          rw [norm_pow]
          exact pow_le_pow_of_le_one (norm_nonneg q) hq_norm.le
            (Nat.le_mul_of_pos_left _ (by omega))
        linarith [norm_add_le (q ^ (c * (n + 1))) (q ^ ((16 - c) * (n + 1)))]
      rw [norm_mul, norm_div]
      calc
        ‖q ^ (c * (n + 1)) + q ^ ((16 - c) * (n + 1))‖ / ‖1 - q ^ (16 * (n + 1))‖ *
            ‖Complex.sin (2 * ((n : ℂ) + 1) * z)‖
          ≤ (2 * ‖q‖ ^ (n + 1)) / (1 - ‖Q‖) * Real.exp (2 * |z.im|) ^ (n + 1) :=
            mul_le_mul (div_le_div₀ (by positivity) hnum (by linarith) hden) (hsin_le n)
              (norm_nonneg _) (by positivity)
        _ = 2 * ρ ^ (n + 1) / (1 - ‖Q‖) := by
            dsimp only [ρ]; rw [mul_pow]; ring
    have hsub : (∑' n : ℕ, (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
          q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
          (1 - q ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * z)) =
        (∑' n : ℕ, (q ^ (a * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
          (1 - q ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * z)) -
        (∑' n : ℕ, (q ^ (b * (n + 1)) + q ^ ((16 - b) * (n + 1))) /
          (1 - q ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * z)) := by
      rw [← (hs_pair a ha1 (by omega)).tsum_sub (hs_pair b (by omega) (by omega))]
      refine tsum_congr fun n => by ring
    rw [hsub, hla, hlb]
    -- Apply `jacobiThetaOneSine_logDeriv_diff` at α = a * πτ, β = b * πτ.
    have hdiff_strip : ∀ w : ℂ, 0 < w.im → w.im < Real.pi * (16 * τ).im →
        DifferentiableAt ℂ θ w ∧ θ w ≠ 0 := by
      intro w hw1 hw2
      refine ⟨?_, jacobiThetaOneSine_ne_zero_of_strip hτ16 hw1 hw2⟩
      have hx : ‖Complex.exp (2 * Complex.I * w)‖ < 1 := by
        rw [Complex.norm_exp]
        have hre : (2 * Complex.I * w).re = -(2 * w.im) := by simp [mul_assoc]
        rw [hre, Real.exp_lt_one_iff]; linarith
      have hy : ‖Q * Complex.exp (-(2 * Complex.I * w))‖ < 1 := by
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
        have hre1 : (2 * Real.pi * Complex.I * (16 * τ)).re = -(2 * Real.pi * (16 * τ).im) := by
          simp [mul_assoc]
        have hre2 : (-(2 * Complex.I * w)).re = 2 * w.im := by simp [mul_assoc]
        rw [hre1, hre2, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
      refine (hasDerivAt_jacobiThetaOneSine hτ16 ?_ ?_).differentiableAt
      · intro n h
        have hlt : ‖Q * Complex.exp (2 * Complex.I * w) * Q ^ n‖ < 1 := by
          rw [norm_mul, norm_mul, norm_pow]
          calc
            ‖Q‖ * ‖Complex.exp (2 * Complex.I * w)‖ * ‖Q‖ ^ n ≤
                ‖Q‖ * ‖Complex.exp (2 * Complex.I * w)‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg Q) hQ_norm.le) (by positivity)
            _ < 1 := by
              have := mul_lt_mul'' hQ_norm hx (norm_nonneg _) (norm_nonneg _)
              linarith
        rw [h, norm_one] at hlt
        exact lt_irrefl 1 hlt
      · intro n h
        rcases n with _ | n
        · simp only [pow_zero, mul_one] at h
          have hgt : 1 < ‖Complex.exp (-(2 * Complex.I * w))‖ := by
            rw [Complex.norm_exp]
            have hre : (-(2 * Complex.I * w)).re = 2 * w.im := by
              simp [Complex.mul_re, Complex.mul_im]
            rw [hre, Real.one_lt_exp_iff]; linarith
          simp [h] at hgt
        · have hlt : ‖Complex.exp (-(2 * Complex.I * w)) * Q ^ (n + 1)‖ < 1 := by
            rw [pow_succ', ← mul_assoc, mul_comm (Complex.exp _) Q, norm_mul, norm_pow]
            exact (mul_le_of_le_one_right (norm_nonneg _)
              (pow_le_one₀ (norm_nonneg Q) hQ_norm.le)).trans_lt hy
          rw [h, norm_one] at hlt
          exact lt_irrefl 1 hlt
    have hdiff_neg : ∀ w : ℂ, 0 < (-w).im → (-w).im < Real.pi * (16 * τ).im →
        DifferentiableAt ℂ θ w ∧ θ w ≠ 0 := by
      intro w hw1 hw2
      obtain ⟨hd, hne⟩ := hdiff_strip (-w) hw1 hw2
      refine ⟨?_, ?_⟩
      · have hfn : θ = fun u => -θ (-u) := funext fun u => by
          dsimp only [θ]
          rw [jacobiThetaOneSine_neg u (16 * τ) hτ16, neg_neg]
        rw [hfn]
        exact (hd.comp w differentiableAt_id.neg).neg
      · dsimp only [θ] at hne ⊢
        rw [show w = -(-w) by ring, jacobiThetaOneSine_neg (-w) (16 * τ) hτ16]
        exact neg_ne_zero.mpr hne
    have hstrip_im : ∀ c : ℕ, 1 ≤ c → c ≤ 7 →
        (0 < (z + (c : ℂ) * πτ).im ∧ (z + (c : ℂ) * πτ).im < Real.pi * (16 * τ).im) ∧
        (0 < (-(z - (c : ℂ) * πτ)).im ∧
          (-(z - (c : ℂ) * πτ)).im < Real.pi * (16 * τ).im) := by
      intro c hc1 hc7
      have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
      have hcR7 : (c : ℝ) ≤ 7 := by exact_mod_cast hc7
      have hpiτ : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
      have hz1 := neg_lt_of_abs_lt hz
      have hz2 := lt_of_abs_lt hz
      have him : ((c : ℂ) * πτ).im = (c : ℝ) * (Real.pi * τ.im) := by
        dsimp only [πτ]; simp
      have h16 : Real.pi * (16 * τ).im = 16 * (Real.pi * τ.im) := by simp; ring
      rw [Complex.add_im, Complex.neg_im, Complex.sub_im, him, h16]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    obtain ⟨⟨hap1, hap2⟩, ⟨ham1, ham2⟩⟩ := hstrip_im a ha1 (by omega)
    obtain ⟨⟨hbp1, hbp2⟩, ⟨hbm1, hbm2⟩⟩ := hstrip_im b (by omega) hb7
    obtain ⟨hdap, hneap⟩ := hdiff_strip _ hap1 hap2
    obtain ⟨hdam, hneam⟩ := hdiff_neg _ ham1 ham2
    obtain ⟨hdbp, hnebp⟩ := hdiff_strip _ hbp1 hbp2
    obtain ⟨hdbm, hnebm⟩ := hdiff_neg _ hbm1 hbm2
    have hld := jacobiThetaOneSine_logDeriv_diff hτ16 hdap.hasDerivAt hdam.hasDerivAt
      hdbp.hasDerivAt hdbm.hasDerivAt hneap hneam hnebp hnebm
    rw [show (b : ℂ) * πτ + (a : ℂ) * πτ = ((b : ℂ) + (a : ℂ)) * πτ by ring,
      show (b : ℂ) * πτ - (a : ℂ) * πτ = ((b : ℂ) - (a : ℂ)) * πτ by ring] at hld
    calc
      (deriv θ (z + (a : ℂ) * πτ) / θ (z + (a : ℂ) * πτ) +
          deriv θ (z - (a : ℂ) * πτ) / θ (z - (a : ℂ) * πτ)) / 4 -
        (deriv θ (z + (b : ℂ) * πτ) / θ (z + (b : ℂ) * πτ) +
          deriv θ (z - (b : ℂ) * πτ) / θ (z - (b : ℂ) * πτ)) / 4
        = (deriv θ (z + (a : ℂ) * πτ) / θ (z + (a : ℂ) * πτ) +
            deriv θ (z - (a : ℂ) * πτ) / θ (z - (a : ℂ) * πτ) -
            deriv θ (z + (b : ℂ) * πτ) / θ (z + (b : ℂ) * πτ) -
            deriv θ (z - (b : ℂ) * πτ) / θ (z - (b : ℂ) * πτ)) / 4 := by ring
      _ = _ := by rw [hld]; ring
  constructor
  · have h1 := hmaster 1 7 (by decide) (by decide) (by decide) (by decide)
    simpa only [Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.reduceSub,
      show (7 : ℂ) + 1 = 8 by norm_num, show (7 : ℂ) - 1 = 6 by norm_num] using h1
  · have h2 := hmaster 3 5 (by decide) (by decide) (by decide) (by decide)
    simp only [Nat.cast_ofNat, Nat.reduceSub,
      show (5 : ℂ) + 3 = 8 by norm_num, show (5 : ℂ) - 3 = 2 by norm_num] at h2
    convert h2 using 2
    ring

/-! ### Corollaries: Theorems 1, 2, and 3 from the master sine Lambert identity -/

namespace ramanujanOrderSixteen_corollaries

local notation "P" => qPochhammerInfRaw
local notation "θr" => ramanujanThetaRaw

private lemma exists_tau_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ τ : ℂ, 0 < τ.im ∧ Complex.exp (2 * Real.pi * Complex.I * τ) = q := by
  refine ⟨Complex.log q / (2 * Real.pi * Complex.I), ?_, ?_⟩
  · have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hlog : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq0) hq
    have hre : (Complex.log q).re = Real.log ‖q‖ := Complex.log_re q
    have hden : (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hden, div_mul_eq_div_div, Complex.div_I, Complex.neg_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, Complex.div_ofReal_re, hre]
    exact neg_pos.mpr (div_neg_of_neg_of_pos hlog hpi)
  · have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [mul_div_cancel₀ _ hne]
    exact Complex.exp_log hq0

private lemma poch_pair {Q : ℂ} (hQ : ‖Q‖ < 1) (a : ℂ) :
    P a Q * P (-a) Q = P (a ^ 2) (Q ^ 2) := by
  apply ((hasProd_qPochhammerInf a Q hQ).mul (hasProd_qPochhammerInf (-a) Q hQ)).unique
  exact (hasProd_qPochhammerInf (a ^ 2) (Q ^ 2) (norm_pow_lt hQ two_ne_zero)).congr_fun
    fun n => by ring

private lemma poch_cube_root_prod {Q ω : ℂ} (hQ : ‖Q‖ < 1)
    (hω3 : ω ^ 3 = 1) (hωsum : 1 + ω + ω ^ 2 = 0) (a : ℂ) :
    P a Q * P (ω * a) Q * P (ω ^ 2 * a) Q = P (a ^ 3) (Q ^ 3) := by
  have hp := ((hasProd_qPochhammerInf a Q hQ).mul (hasProd_qPochhammerInf (ω * a) Q hQ)).mul
    (hasProd_qPochhammerInf (ω ^ 2 * a) Q hQ)
  apply hp.unique
  refine (hasProd_qPochhammerInf (a ^ 3) (Q ^ 3) (norm_pow_lt hQ (by decide))).congr_fun fun n => ?_
  have hx : ∀ x : ℂ, (1 - x) * (1 - ω * x) * (1 - ω ^ 2 * x) = 1 - x ^ 3 := fun x => by
    linear_combination (-x + ω * x ^ 2) * hωsum + (-x ^ 3) * hω3
  simpa only [mul_pow, ← pow_mul, mul_comm 3 n, mul_assoc] using hx (a * Q ^ n)

private lemma poch_split_two {Q : ℂ} (hQ : ‖Q‖ < 1) (a : ℂ) :
    P a Q = P a (Q ^ 2) * P (a * Q) (Q ^ 2) := by
  simpa [Fin.prod_univ_two, pow_zero, pow_one, mul_one] using
    qPochhammerInfRaw_split a Q hQ 2

private lemma theta16_at_c_pi_tau {τ : ℂ} (hτ : 0 < τ.im) (c : ℕ) (hc : c ≤ 16) :
    let q := Complex.exp (2 * Real.pi * Complex.I * τ)
    let s := Complex.exp (Real.pi * Complex.I * τ)
    jacobiThetaOneSine ((c : ℂ) * (Real.pi * τ)) (16 * τ) (by simp [hτ]) =
      Complex.I * q ^ 2 * s⁻¹ ^ c *
        (P (q ^ 16) (q ^ 16) * P (q ^ c) (q ^ 16) * P (q ^ (16 - c)) (q ^ 16)) := by
  intro q s
  have hτ16 : 0 < (16 * τ).im := by simp [hτ]
  have hq_norm : ‖q‖ < 1 := by
    dsimp only [q]; simpa using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  have hQ_norm : ‖q ^ 16‖ < 1 := norm_pow_lt hq_norm (by decide)
  have hr : Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) = q ^ 2 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hQ : Complex.exp (2 * Real.pi * Complex.I * (16 * τ)) = q ^ 16 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hs2 : s ^ 2 = q := by
    dsimp only [s, q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have he1 : Complex.exp (Complex.I * ((c : ℂ) * (Real.pi * τ))) = s ^ c := by
    dsimp only [s]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have he2 : Complex.exp (2 * Complex.I * ((c : ℂ) * (Real.pi * τ))) = q ^ c := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have he3 : Complex.exp (-(2 * Complex.I * ((c : ℂ) * (Real.pi * τ)))) = (q ^ c)⁻¹ := by
    rw [Complex.exp_neg, he2]
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  rw [jacobiThetaOneSine_eq_qPochhammer _ (16 * τ) hτ16, hr, hQ, he1, he2, he3,
    poch_succ ((q ^ c)⁻¹) (q ^ 16) hQ_norm, poch_succ (q ^ c) (q ^ 16) hQ_norm]
  have hq16c : (q ^ c)⁻¹ * q ^ 16 = q ^ (16 - c) := by
    have h16 : q ^ (c + (16 - c)) = q ^ 16 := by rw [Nat.add_sub_cancel' hc]
    rw [← h16, pow_add, inv_mul_cancel_left₀ (pow_ne_zero c hq0)]
  have hq16p : q ^ 16 * q ^ c = q ^ c * q ^ 16 := mul_comm _ _
  have hsc : s ^ c * (1 - (q ^ c)⁻¹) = -s⁻¹ ^ c * (1 - q ^ c) := by
    rw [← hs2, ← pow_mul, mul_comm 2 c, pow_mul, inv_pow]
    field_simp [pow_ne_zero c hs0]
    ring
  rw [hq16c, hq16p]
  calc
    -Complex.I * q ^ 2 * s ^ c *
        (P (q ^ 16) (q ^ 16) * P (q ^ c * q ^ 16) (q ^ 16) *
          ((1 - (q ^ c)⁻¹) * P (q ^ (16 - c)) (q ^ 16)))
      = -Complex.I * q ^ 2 * (s ^ c * (1 - (q ^ c)⁻¹)) *
          (P (q ^ 16) (q ^ 16) * P (q ^ c * q ^ 16) (q ^ 16) * P (q ^ (16 - c)) (q ^ 16)) := by
        ring
    _ = _ := by rw [hsc]; ring

private lemma theta16_at_eight {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (2 * Real.pi * Complex.I * τ)
    jacobiThetaOneSine (8 * (Real.pi * τ)) (16 * τ) (by simp [hτ]) =
      Complex.I * q⁻¹ ^ 2 * (P (q ^ 8) (q ^ 8) ^ 2 / P (q ^ 16) (q ^ 16)) := by
  intro q
  have hq_norm : ‖q‖ < 1 := by
    dsimp only [q]; simpa using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  have h8_norm : ‖q ^ 8‖ < 1 := norm_pow_lt hq_norm (by decide)
  have h16_ne : P (q ^ 16) (q ^ 16) ≠ 0 := poch_ne_zero (norm_pow_lt hq_norm (by decide))
    (norm_pow_lt hq_norm (by decide))
  have hs2 : Complex.exp (Real.pi * Complex.I * τ) ^ 2 = q := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hs8 : (Complex.exp (Real.pi * Complex.I * τ))⁻¹ ^ 8 = (q⁻¹) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, inv_pow, hs2]
  have hsp : P (q ^ 8) (q ^ 8) = P (q ^ 8) (q ^ 16) * P (q ^ 16) (q ^ 16) := by
    have h82 : (q ^ 8) ^ 2 = q ^ 16 := by rw [← pow_mul]
    have h88 : q ^ 8 * q ^ 8 = q ^ 16 := by rw [← pow_add]
    have h := poch_split_two h8_norm (q ^ 8)
    rw [h82, h88] at h
    exact h
  have h8 := theta16_at_c_pi_tau hτ 8 (by decide)
  simp only [Nat.cast_ofNat, Nat.reduceSub] at h8
  have hq_def : Complex.exp (2 * Real.pi * Complex.I * τ) = q := rfl
  rw [hq_def] at h8
  rw [h8, hs8, hsp]
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  field_simp [hq0, h16_ne]

/-! #### Theorem 1: `lambert_order_sixteen_weight_n` -/

private lemma hasDerivAt_lambert_sine_zero {q τ : ℂ} (hq : ‖q‖ < 1) (hτ : 0 < τ.im)
    (hq_eq : Complex.exp (2 * Real.pi * Complex.I * τ) = q)
    (a b : ℕ) (ha1 : 1 ≤ a) (hab : a < b) (hb7 : b ≤ 7) :
    let c : ℕ → ℂ := fun n =>
      (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
        q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
        (1 - q ^ (16 * (n + 1)))
    HasDerivAt (fun z : ℂ => ∑' n : ℕ, c n * Complex.sin (2 * ((n : ℂ) + 1) * z))
      (∑' n : ℕ, c n * (2 * ((n : ℂ) + 1))) 0 := by
  intro c
  have h16_lt : ‖q ^ 16‖ < 1 := norm_pow_lt hq (by decide)
  have hc_bound : ∀ n : ℕ, ‖c n‖ ≤ 4 * ‖q‖ ^ (n + 1) / (1 - ‖q ^ 16‖) := by
    intro n
    dsimp only [c]
    rw [norm_div]
    have hden : 1 - ‖q ^ 16‖ ≤ ‖1 - q ^ (16 * (n + 1))‖ := by
      have h1' := norm_sub_norm_le (1 : ℂ) (q ^ (16 * (n + 1)))
      rw [norm_one, pow_mul, norm_pow, ← pow_mul] at h1'
      have h2' : ‖q ^ 16‖ ^ (n + 1) ≤ ‖q ^ 16‖ := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h16_lt.le)
      rw [pow_mul] at h1'
      have h1'' : 1 - ‖q ^ 16‖ ^ (n + 1) ≤ ‖1 - q ^ (16 * (n + 1))‖ := by
        simpa only [← pow_mul] using h1'
      linarith
    have hpow : ∀ k : ℕ, 1 ≤ k → ‖q ^ (k * (n + 1))‖ ≤ ‖q‖ ^ (n + 1) :=
      fun k hk => by
      rw [norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_left _ hk)
    have hnum : ‖q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
        q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))‖ ≤ 4 * ‖q‖ ^ (n + 1) := by
      have h1' := hpow a ha1
      have h2' := hpow b (by omega)
      have h3' := hpow (16 - b) (by omega)
      have h4' := hpow (16 - a) (by omega)
      have hn1 := norm_add_le
        (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) - q ^ ((16 - b) * (n + 1)))
        (q ^ ((16 - a) * (n + 1)))
      have hn2 := norm_sub_le
        (q ^ (a * (n + 1)) - q ^ (b * (n + 1))) (q ^ ((16 - b) * (n + 1)))
      have hn3 := norm_sub_le (q ^ (a * (n + 1))) (q ^ (b * (n + 1)))
      linarith
    exact div_le_div₀ (by positivity) hnum (by linarith) hden
  let δ : ℝ := Real.pi * τ.im / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  set ρ : ℝ := ‖q‖ * Real.exp (Real.pi * τ.im)
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]
    rw [← hq_eq, Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * τ).re = -(2 * Real.pi * τ.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, ← Real.exp_add, Real.exp_lt_one_iff]
    have : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
    linarith
  have hu_sum : Summable (fun n : ℕ =>
      (8 / (1 - ‖q ^ 16‖)) * (((n : ℝ) + 1) * ρ ^ (n + 1))) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) * ρ ^ n) := by
      have h0 := summable_norm_pow_mul_geometric_of_norm_lt_one 1
        (r := ρ) (by simpa [Real.norm_of_nonneg hρ_nn] using hρ_lt)
      simpa only [pow_one, Real.norm_of_nonneg hρ_nn, norm_pow, norm_mul,
        Real.norm_natCast] using h0
    have h2 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ρ ^ (n + 1)) :=
      h1.comp_injective Nat.succ_injective
    simpa only [Nat.cast_add, Nat.cast_one] using h2.mul_left (8 / (1 - ‖q ^ 16‖))
  have h0_sum : Summable (fun n : ℕ => c n * Complex.sin (2 * ((n : ℂ) + 1) * 0)) := by
    simp [summable_zero]
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun n z => c n * Complex.sin (2 * ((n : ℂ) + 1) * z))
    (g' := fun n z => c n * (Complex.cos (2 * ((n : ℂ) + 1) * z) * (2 * ((n : ℂ) + 1))))
    hu_sum Metric.isOpen_ball (convex_ball (0 : ℂ) δ).isPreconnected
    (fun n y _ => by
      have hlin : HasDerivAt (fun z : ℂ => 2 * ((n : ℂ) + 1) * z) (2 * ((n : ℂ) + 1)) y := by
        simpa only [mul_one] using (hasDerivAt_id' y).const_mul (2 * ((n : ℂ) + 1))
      exact hlin.csin.const_mul (c n))
    (fun n y hy => by
      have hy_im : |y.im| ≤ δ := by
        have h1' : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        exact (Complex.abs_im_le_norm y).trans h1'.le
      have hcos : ‖Complex.cos (2 * ((n : ℂ) + 1) * y)‖ ≤
          Real.exp (Real.pi * τ.im) ^ (n + 1) := by
        rw [Complex.cos, norm_div, Complex.norm_ofNat]
        have h1' : ‖Complex.exp ((2 * ((n : ℂ) + 1) * y) * Complex.I)‖ ≤
            Real.exp (Real.pi * τ.im) ^ (n + 1) := by
          rw [Complex.norm_exp, ← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hre : ((2 * ((n : ℂ) + 1) * y) * Complex.I).re =
              -(2 * ((n : ℝ) + 1) * y.im) := by simp [Complex.mul_re, Complex.mul_im]
          rw [hre]; push_cast
          have := neg_le_abs y.im
          dsimp only [δ] at hy_im
          nlinarith
        have h2' : ‖Complex.exp (-(2 * ((n : ℂ) + 1) * y) * Complex.I)‖ ≤
            Real.exp (Real.pi * τ.im) ^ (n + 1) := by
          rw [Complex.norm_exp, ← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hre : (-(2 * ((n : ℂ) + 1) * y) * Complex.I).re =
              2 * ((n : ℝ) + 1) * y.im := by simp [Complex.mul_re, Complex.mul_im]
          rw [hre]; push_cast
          have := le_abs_self y.im
          dsimp only [δ] at hy_im
          nlinarith
        linarith [norm_add_le (Complex.exp ((2 * ((n : ℂ) + 1) * y) * Complex.I))
          (Complex.exp (-(2 * ((n : ℂ) + 1) * y) * Complex.I))]
      have h2n : ‖(2 * ((n : ℂ) + 1))‖ = 2 * ((n : ℝ) + 1) := by
        have : (2 * ((n : ℂ) + 1)) = (((2 * ((n : ℝ) + 1) : ℝ)) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [norm_mul, norm_mul, h2n]
      calc
        ‖c n‖ * (‖Complex.cos (2 * ((n : ℂ) + 1) * y)‖ * (2 * ((n : ℝ) + 1)))
          ≤ (4 * ‖q‖ ^ (n + 1) / (1 - ‖q ^ 16‖)) *
              (Real.exp (Real.pi * τ.im) ^ (n + 1) * (2 * ((n : ℝ) + 1))) :=
            mul_le_mul (hc_bound n)
              (mul_le_mul_of_nonneg_right hcos (by positivity)) (by positivity) (by positivity)
        _ = (8 / (1 - ‖q ^ 16‖)) * (((n : ℝ) + 1) * ρ ^ (n + 1)) := by
            dsimp only [ρ]; rw [mul_pow]; ring)
    (Metric.mem_ball_self hδ) h0_sum (Metric.mem_ball_self hδ)
  simpa only [mul_zero, Complex.cos_zero, one_mul] using hd

private lemma weight_n_of_pair {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (a b : ℕ) (hpair : (a = 1 ∧ b = 7) ∨ (a = 3 ∧ b = 5)) :
    (∑' n : ℕ, ((n : ℂ) + 1) *
        (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
          q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
          (1 - q ^ (16 * (n + 1)))) =
      q ^ a * P (q ^ 16) (q ^ 16) ^ 2 * P (q ^ 8) (q ^ 8) ^ 2 *
          (P (q ^ (b - a)) (q ^ 16) * P (q ^ (16 - (b - a))) (q ^ 16)) /
        (P (q ^ a) (q ^ 16) * P (q ^ b) (q ^ 16) *
            P (q ^ (16 - b)) (q ^ 16) * P (q ^ (16 - a)) (q ^ 16)) ^ 2 := by
  have ha1 : 1 ≤ a := by omega
  have hab : a < b := by omega
  have hb7 : b ≤ 7 := by omega
  have hab8 : a + b = 8 := by omega
  obtain ⟨τ, hτ, hq_eq⟩ := exists_tau_of_norm_lt_one hq hq0
  have hτ16 : 0 < (16 * τ).im := by simp [hτ]
  set θ : ℂ → ℂ := fun w => jacobiThetaOneSine w (16 * τ) hτ16
  set πτ : ℂ := Real.pi * τ
  set c : ℕ → ℂ := fun n =>
    (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
      q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
      (1 - q ^ (16 * (n + 1)))
  have h16_lt : ‖q ^ 16‖ < 1 := norm_pow_lt hq (by decide)
  let δ : ℝ := Real.pi * τ.im / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hd_lhs :
      HasDerivAt (fun z : ℂ => ∑' n : ℕ, c n * Complex.sin (2 * ((n : ℂ) + 1) * z))
      (∑' n : ℕ, c n * (2 * ((n : ℂ) + 1))) 0 :=
    hasDerivAt_lambert_sine_zero hq hτ hq_eq a b ha1 hab hb7
  -- Differentiate RHS at z = 0.
  let K : ℂ := -(deriv θ 0 * θ (8 * πτ) * θ (((b : ℂ) - (a : ℂ)) * πτ))
  let D : ℂ → ℂ := fun z =>
    4 * θ (z + (a : ℂ) * πτ) * θ (z - (a : ℂ) * πτ) *
      θ (z + (b : ℂ) * πτ) * θ (z - (b : ℂ) * πτ)
  have hD0_ne : D 0 ≠ 0 := by
    dsimp only [D]
    have hstrip : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → θ ((k : ℂ) * πτ) ≠ 0 :=
      fun k hk1 hk7 => by
      refine jacobiThetaOneSine_ne_zero_of_strip hτ16 ?_ ?_
      · have : ((k : ℂ) * πτ).im = (k : ℝ) * (Real.pi * τ.im) := by dsimp only [πτ]; simp
        rw [this]
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hpiτ : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
        nlinarith
      · have : ((k : ℂ) * πτ).im = (k : ℝ) * (Real.pi * τ.im) := by dsimp only [πτ]; simp
        have h16 : Real.pi * (16 * τ).im = 16 * (Real.pi * τ.im) := by simp; ring
        rw [this, h16]
        have hkR : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
        have hpiτ : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
        nlinarith
    have ha_ne := hstrip a ha1 (by omega)
    have hb_ne := hstrip b (by omega) hb7
    have han_ne : θ (-((a : ℂ) * πτ)) ≠ 0 := by
      dsimp only [θ]; rw [jacobiThetaOneSine_neg]; exact neg_ne_zero.mpr ha_ne
    have hbn_ne : θ (-((b : ℂ) * πτ)) ≠ 0 := by
      dsimp only [θ]; rw [jacobiThetaOneSine_neg]; exact neg_ne_zero.mpr hb_ne
    simp only [zero_add, zero_sub]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha_ne) han_ne) hb_ne)
      hbn_ne
  have hD_cont : ContinuousAt D 0 := by
    -- Use continuity of θ from its q-Pochhammer representation.
    have hQ : ‖Complex.exp (2 * Real.pi * Complex.I * (16 * τ))‖ < 1 := by
      simpa using norm_exp_pi_I_mul_lt hτ16 (c := 2) zero_lt_two
    have hcont_P : ∀ (Q : ℂ), ‖Q‖ < 1 → Continuous (fun u => P u Q) := by
      intro Q hQ
      rw [continuous_iff_continuousAt]
      intro u₀
      obtain ⟨M, hM⟩ : ∃ M : ℕ, (‖u₀‖ + 1) * ‖Q‖ ^ M ≤ 1 / 2 := by
        have ht : Filter.Tendsto (fun n : ℕ => (‖u₀‖ + 1) * ‖Q‖ ^ n)
            Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ).const_mul (‖u₀‖ + 1)
        exact (ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
      have hM_all : ∀ n : ℕ, (u₀ * Q ^ M) * Q ^ n ≠ 1 := fun n h => by
        have hlt : ‖(u₀ * Q ^ M) * Q ^ n‖ < 1 := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          calc
            ‖u₀‖ * ‖Q‖ ^ M * ‖Q‖ ^ n ≤ (‖u₀‖ + 1) * ‖Q‖ ^ M * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                (pow_le_one₀ (norm_nonneg Q) hQ.le) (by positivity) (by positivity)
            _ ≤ 1 / 2 := by linarith
            _ < 1 := by norm_num
        simp [h] at hlt
      have htail_c : ContinuousAt (fun u => P (u * Q ^ M) Q) u₀ := by
        have hd := HasDerivAt.comp u₀
          (hasDerivAt_qPochhammerInfRaw (u₀ := u₀ * Q ^ M) hQ hM_all)
          ((hasDerivAt_id' u₀).mul_const (Q ^ M))
        simpa only [Function.comp_def] using hd.continuousAt
      have hfin_c : ContinuousAt (fun u => ∏ i ∈ Finset.range M, (1 - u * Q ^ i)) u₀ := by
        have hc : ∀ K : ℕ,
            Continuous (fun u : ℂ => ∏ i ∈ Finset.range K, (1 - u * Q ^ i)) := by
          intro K
          induction K with
          | zero => simpa using continuous_const
          | succ K ih =>
            have : (fun u : ℂ => ∏ i ∈ Finset.range (K + 1), (1 - u * Q ^ i)) =
                fun u => (∏ i ∈ Finset.range K, (1 - u * Q ^ i)) * (1 - u * Q ^ K) :=
              funext fun u => Finset.prod_range_succ _ K
            rw [this]
            exact ih.mul (continuous_const.sub (continuous_id.mul continuous_const))
        exact (hc M).continuousAt
      have heq : (fun u => P u Q) =
          fun u => (∏ i ∈ Finset.range M, (1 - u * Q ^ i)) * P (u * Q ^ M) Q :=
        funext fun u => poch_split_at u Q hQ M
      rw [heq]
      exact ContinuousAt.mul hfin_c htail_c
    have hθ_cont : Continuous θ := by
      have heq : θ = fun w => -Complex.I * Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) *
          Complex.exp (Complex.I * w) *
          (P (Complex.exp (2 * Real.pi * Complex.I * (16 * τ)))
            (Complex.exp (2 * Real.pi * Complex.I * (16 * τ))) *
           P (Complex.exp (2 * Real.pi * Complex.I * (16 * τ)) * Complex.exp (2 * Complex.I * w))
            (Complex.exp (2 * Real.pi * Complex.I * (16 * τ))) *
           P (Complex.exp (-(2 * Complex.I * w)))
            (Complex.exp (2 * Real.pi * Complex.I * (16 * τ)))) :=
        funext fun w => jacobiThetaOneSine_eq_qPochhammer w (16 * τ) hτ16
      rw [heq]
      fun_prop (disch := exact hQ)
    dsimp only [D]
    fun_prop
  have hd_rhs : HasDerivAt (fun z : ℂ => K * θ (2 * z) / D z)
      (K * (2 * deriv θ 0) / D 0) 0 := by
    have hd0 : HasDerivAt θ (deriv θ 0) 0 :=
      (hasDerivAt_jacobiThetaOneSine_zero (16 * τ) hτ16).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun z : ℂ => θ (2 * z)) (2 * deriv θ 0) 0 := by
      have h1' : HasDerivAt (fun z : ℂ => 2 * z) 2 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ)
      have h2' := HasDerivAt.comp (0 : ℂ) (by simpa only [mul_zero] using hd0) h1'
      simpa only [Function.comp_def, mul_comm (deriv θ 0) 2] using h2'
    have hN : HasDerivAt (fun z : ℂ => K * θ (2 * z)) (K * (2 * deriv θ 0)) 0 :=
      hd2.const_mul K
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : θ 0 = 0 := jacobiThetaOneSine_zero (16 * τ) hτ16
    have hslope : Filter.Tendsto (fun t : ℂ => t⁻¹ • (K * θ (2 * (0 + t)) - K * θ (2 * 0)))
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (K * (2 * deriv θ 0))) :=
      hasDerivAt_iff_tendsto_slope_zero.mp hN
    have hDinv : Filter.Tendsto (fun t : ℂ => (D (0 + t))⁻¹)
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds ((D 0)⁻¹)) := by
      have hc : ContinuousAt (fun t : ℂ => (D t)⁻¹) 0 := hD_cont.inv₀ hD0_ne
      simpa only [zero_add] using tendsto_nhdsWithin_of_tendsto_nhds hc
    have hmul' := Filter.Tendsto.mul hslope hDinv
    rw [← div_eq_mul_inv] at hmul'
    refine hmul'.congr fun t => ?_
    simp only [zero_add, mul_zero, h0, mul_zero, zero_div, sub_zero, smul_eq_mul]
    ring
  -- LHS and RHS agree on ball 0 δ by `lambert_order_sixteen_sine_eq_jacobiThetaOne`.
  have hev : (fun z : ℂ => ∑' n : ℕ, c n * Complex.sin (2 * ((n : ℂ) + 1) * z)) =ᶠ[nhds 0]
      fun z : ℂ => K * θ (2 * z) / D z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz_ball
    have hz : |z.im| < Real.pi * τ.im := by
      have h1' : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
      have h2' := (Complex.abs_im_le_norm z).trans_lt h1'
      have hpiτ : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
      dsimp only [δ] at h2'
      linarith
    have hm := lambert_order_sixteen_sine_eq_jacobiThetaOne τ z hτ hz
    dsimp only at hm
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1' := hm.1
      rw [hq_eq] at h1'
      dsimp only [c, K, D]
      simp only [one_mul, Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub,
        show (7 : ℂ) - 1 = 6 by norm_num]
      convert h1' using 1
      ring
    · have h2' := hm.2
      rw [hq_eq] at h2'
      dsimp only [c, K, D]
      simp only [Nat.cast_ofNat, Nat.reduceSub, show (5 : ℂ) - 3 = 2 by norm_num]
      convert h2' using 1
      ring
  have heq_deriv : (∑' n : ℕ, c n * (2 * ((n : ℂ) + 1))) = K * (2 * deriv θ 0) / D 0 :=
    (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have h2lhs : (∑' n : ℕ, c n * (2 * ((n : ℂ) + 1))) =
      2 * ∑' n : ℕ, ((n : ℂ) + 1) *
        (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
          q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
          (1 - q ^ (16 * (n + 1))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => by dsimp only [c]; ring
  rw [h2lhs] at heq_deriv
  have hres : (∑' n : ℕ, ((n : ℂ) + 1) *
        (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
          q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
          (1 - q ^ (16 * (n + 1)))) = K * deriv θ 0 / D 0 := by
    linear_combination heq_deriv / 2
  rw [hres]
  -- Evaluate K * deriv θ 0 / D 0 in terms of q-Pochhammer products!
  have hd0_val : deriv θ 0 = 2 * q ^ 2 * P (q ^ 16) (q ^ 16) ^ 3 := by
    have h1' := (hasDerivAt_jacobiThetaOneSine_zero (16 * τ) hτ16).deriv
    have hr : Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) = q ^ 2 := by
      rw [← hq_eq, ← Complex.exp_nat_mul]; congr 1; ring
    have hQ : Complex.exp (2 * Real.pi * Complex.I * (16 * τ)) = q ^ 16 := by
      rw [← hq_eq, ← Complex.exp_nat_mul]; congr 1; ring
    simpa only [θ, hr, hQ] using h1'
  set s := Complex.exp (Real.pi * Complex.I * τ)
  have hs2 : s ^ 2 = q := by
    dsimp only [s]; rw [← hq_eq, ← Complex.exp_nat_mul]; congr 1; ring
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hθ8 :
      θ (8 * πτ) = Complex.I * q⁻¹ ^ 2 * (P (q ^ 8) (q ^ 8) ^ 2 / P (q ^ 16) (q ^ 16)) := by
    simpa only [θ, πτ, hq_eq] using theta16_at_eight hτ
  have hθba : θ (((b : ℂ) - (a : ℂ)) * πτ) =
      Complex.I * q ^ 2 * s⁻¹ ^ (b - a) *
        (P (q ^ 16) (q ^ 16) * P (q ^ (b - a)) (q ^ 16) * P (q ^ (16 - (b - a))) (q ^ 16)) := by
    have hba_cast : ((b : ℂ) - (a : ℂ)) = ((b - a : ℕ) : ℂ) := by
      rw [Nat.cast_sub hab.le]
    rw [hba_cast]
    simpa only [θ, πτ, hq_eq] using theta16_at_c_pi_tau hτ (b - a) (by omega)
  have hθa : θ ((a : ℂ) * πτ) = Complex.I * q ^ 2 * s⁻¹ ^ a *
      (P (q ^ 16) (q ^ 16) * P (q ^ a) (q ^ 16) * P (q ^ (16 - a)) (q ^ 16)) := by
    simpa only [θ, πτ, hq_eq] using theta16_at_c_pi_tau hτ a (by omega)
  have hθb : θ ((b : ℂ) * πτ) = Complex.I * q ^ 2 * s⁻¹ ^ b *
      (P (q ^ 16) (q ^ 16) * P (q ^ b) (q ^ 16) * P (q ^ (16 - b)) (q ^ 16)) := by
    simpa only [θ, πτ, hq_eq] using theta16_at_c_pi_tau hτ b (by omega)
  have hD0_eq : D 0 = 4 * θ ((a : ℂ) * πτ) ^ 2 * θ ((b : ℂ) * πτ) ^ 2 := by
    dsimp only [D]
    simp only [zero_add, zero_sub]
    have h1' : θ (-((a : ℂ) * πτ)) = -θ ((a : ℂ) * πτ) := jacobiThetaOneSine_neg _ _ hτ16
    have h2' : θ (-((b : ℂ) * πτ)) = -θ ((b : ℂ) * πτ) := jacobiThetaOneSine_neg _ _ hτ16
    rw [h1', h2']; ring
  dsimp only [K]
  rw [hD0_eq, hd0_val, hθ8, hθba, hθa, hθb]
  have h16_ne : P (q ^ 16) (q ^ 16) ≠ 0 := poch_ne_zero h16_lt h16_lt
  have hpa_ne : P (q ^ a) (q ^ 16) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by omega)) h16_lt
  have hpb_ne : P (q ^ b) (q ^ 16) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by omega)) h16_lt
  have hp16a_ne : P (q ^ (16 - a)) (q ^ 16) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by omega)) h16_lt
  have hp16b_ne : P (q ^ (16 - b)) (q ^ 16) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by omega)) h16_lt
  have hs_ratio : s⁻¹ ^ (b - a) * (s ^ a) ^ 2 * (s ^ b) ^ 2 = q ^ a * q ^ 4 := by
    have h1 : s⁻¹ ^ (b - a) * s ^ (2 * a + 2 * b) = s ^ (2 * a + 8) := by
      have hexp : 2 * a + 2 * b = (b - a) + (2 * a + 8) := by omega
      rw [hexp, pow_add, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hs0)]
    calc
      s⁻¹ ^ (b - a) * (s ^ a) ^ 2 * (s ^ b) ^ 2
        = s⁻¹ ^ (b - a) * s ^ (2 * a + 2 * b) := by
          rw [← pow_mul, ← pow_mul, mul_comm a 2, mul_comm b 2, mul_assoc, ← pow_add]
      _ = s ^ (2 * a + 8) := h1
      _ = q ^ a * q ^ 4 := by
          rw [pow_add, pow_mul, show (8 : ℕ) = 2 * 4 by decide, pow_mul, hs2]
  have hs_id : (s ^ a) ^ 2 * (s ^ b) ^ 2 = q ^ a * q ^ 4 * s ^ (b - a) := by
    have h1' : s ^ (b - a) * (s⁻¹ ^ (b - a) * (s ^ a) ^ 2 * (s ^ b) ^ 2) =
        s ^ (b - a) * (q ^ a * q ^ 4) := congrArg (s ^ (b - a) * ·) hs_ratio
    rw [← mul_assoc, ← mul_assoc, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ hs0), one_mul] at h1'
    linear_combination h1'
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [inv_pow, inv_pow, inv_pow, inv_pow]
  field_simp [hq0, hs0, Complex.I_ne_zero, h16_ne, hpa_ne, hpb_ne, hp16a_ne, hp16b_ne]
  rw [hI2, mul_assoc _ ((s ^ a) ^ 2) ((s ^ b) ^ 2), hs_id]
  ring

end ramanujanOrderSixteen_corollaries

open ramanujanOrderSixteen_corollaries

/-- **Weighted Lambert series for the continued fractions of order sixteen.** Write
$(a; q)_\infty = \prod_{n \ge 0} (1 - a q^n)$,
$(a_1, \dots, a_k; q)_\infty = (a_1; q)_\infty \cdots (a_k; q)_\infty$ and
$f_k = (q^k; q^k)_\infty$. For every complex number $q$ with $|q| < 1$,
$$\sum_{n \ge 1} n \frac{q^n - q^{7n} - q^{9n} + q^{15n}}{1 - q^{16n}} =
\frac{q f_{16}^2 f_8^2 (q^6, q^{10}; q^{16})_\infty}{(q, q^7, q^9, q^{15}; q^{16})_\infty^2}$$
and
$$\sum_{n \ge 1} n \frac{q^{3n} - q^{5n} - q^{11n} + q^{13n}}{1 - q^{16n}} =
\frac{q^3 f_{16}^2 f_8^2 (q^2, q^{14}; q^{16})_\infty}
{(q^3, q^5, q^{11}, q^{13}; q^{16})_\infty^2}.$$

Source: A. Vanitha, Nasser Abdo Saeed Bulkhali, and M. P. Chaudhary, *On a Ramanujan’s
Continued Fraction of Order Sixteen and New Eisenstein Series Identities*, INTEGERS 25 (2025),
Article A16, Theorem 3, Equations (62)-(63) (`integers-2025-A16-thm-3`). -/
public theorem lambert_order_sixteen_weight_n (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((n : ℂ) + 1) *
        (q ^ (n + 1) - q ^ (7 * (n + 1)) - q ^ (9 * (n + 1)) + q ^ (15 * (n + 1))) /
          (1 - q ^ (16 * (n + 1)))) =
      q * qPochhammerInfRaw (q ^ 16) (q ^ 16) ^ 2 * qPochhammerInfRaw (q ^ 8) (q ^ 8) ^ 2 *
          (qPochhammerInfRaw (q ^ 6) (q ^ 16) * qPochhammerInfRaw (q ^ 10) (q ^ 16)) /
        (qPochhammerInfRaw q (q ^ 16) * qPochhammerInfRaw (q ^ 7) (q ^ 16) *
            qPochhammerInfRaw (q ^ 9) (q ^ 16) * qPochhammerInfRaw (q ^ 15) (q ^ 16)) ^ 2 ∧
    (∑' n : ℕ, ((n : ℂ) + 1) *
        (q ^ (3 * (n + 1)) - q ^ (5 * (n + 1)) - q ^ (11 * (n + 1)) + q ^ (13 * (n + 1))) /
          (1 - q ^ (16 * (n + 1)))) =
      q ^ 3 * qPochhammerInfRaw (q ^ 16) (q ^ 16) ^ 2 * qPochhammerInfRaw (q ^ 8) (q ^ 8) ^ 2 *
          (qPochhammerInfRaw (q ^ 2) (q ^ 16) * qPochhammerInfRaw (q ^ 14) (q ^ 16)) /
        (qPochhammerInfRaw (q ^ 3) (q ^ 16) * qPochhammerInfRaw (q ^ 5) (q ^ 16) *
            qPochhammerInfRaw (q ^ 11) (q ^ 16) * qPochhammerInfRaw (q ^ 13) (q ^ 16)) ^ 2 := by
  by_cases hq0 : q = 0
  · subst q
    simp [zero_pow (Nat.succ_ne_zero _)]
  · constructor
    · have h1 := weight_n_of_pair hq hq0 1 7 (Or.inl ⟨rfl, rfl⟩)
      simpa only [one_mul, pow_one, Nat.reduceSub] using h1
    · have h2 := weight_n_of_pair hq hq0 3 5 (Or.inr ⟨rfl, rfl⟩)
      simpa only [Nat.reduceSub] using h2

/-! #### Theorem 2: `lambert_order_sixteen_legendre_three` -/

namespace ramanujanOrderSixteen_corollaries

local notation "P" => qPochhammerInfRaw

private lemma sin_two_mul_pi_div_three_eq_jacobiSym (n : ℕ) :
    Complex.sin (2 * ((n : ℂ) + 1) * (Real.pi / 3)) =
      ((Real.sqrt 3 : ℂ) / 2) * (jacobiSym ((n : ℤ) + 1) 3 : ℂ) := by
  have hmod : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
  set k : ℕ := (n + 1) / 3
  have hdiv : n + 1 = 3 * k + (n + 1) % 3 := (Nat.div_add_mod (n + 1) 3).symm
  have hjac : jacobiSym ((n : ℤ) + 1) 3 = jacobiSym (((n + 1) % 3 : ℕ) : ℤ) 3 := by
    rw [jacobiSym.mod_left]
    have hm : ((n : ℤ) + 1) % (3 : ℕ) = (((n + 1) % 3 : ℕ) : ℤ) := by omega
    rw [hm]
  rw [hjac]
  rcases hmod with hr | hr | hr
  · have harg : 2 * ((n : ℂ) + 1) * (Real.pi / 3) = 0 + (k : ℂ) * (2 * Real.pi) := by
      have : ((n : ℂ) + 1) = 3 * (k : ℂ) := by exact_mod_cast (by omega : n + 1 = 3 * k)
      rw [this]; ring
    rw [harg, hr, Complex.sin_add_nat_mul_two_pi, Complex.sin_zero]
    simp [jacobiSym.zero_left]
  · have harg : 2 * ((n : ℂ) + 1) * (Real.pi / 3) =
        2 * Real.pi / 3 + (k : ℂ) * (2 * Real.pi) := by
      have : ((n : ℂ) + 1) = 3 * (k : ℂ) + 1 := by exact_mod_cast (by omega : n + 1 = 3 * k + 1)
      rw [this]; ring
    have hj1 : jacobiSym (1 : ℤ) 3 = 1 := jacobiSym.one_left 3
    rw [harg, hr, Nat.cast_one, hj1, Int.cast_one, mul_one, Complex.sin_add_nat_mul_two_pi]
    have hpi : (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hpi, ← Complex.ofReal_sin, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    push_cast; rfl
  · have harg : 2 * ((n : ℂ) + 1) * (Real.pi / 3) =
        Real.pi / 3 + Real.pi + (k : ℂ) * (2 * Real.pi) := by
      have : ((n : ℂ) + 1) = 3 * (k : ℂ) + 2 := by exact_mod_cast (by omega : n + 1 = 3 * k + 2)
      rw [this]; ring
    have hj2 : jacobiSym (2 : ℤ) 3 = -1 := by
      rw [jacobiSym.at_two (by decide : Odd (3 : ℕ))]
      decide
    rw [harg, hr, Nat.cast_ofNat, hj2, Int.cast_neg, Int.cast_one, mul_neg_one,
      Complex.sin_add_nat_mul_two_pi]
    have hpi : ((Real.pi : ℂ) / 3 + Real.pi) = ((Real.pi / 3 + Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpi, ← Complex.ofReal_sin, Real.sin_add_pi, Real.sin_pi_div_three]
    push_cast; ring

private lemma omega_props :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    ω ^ 3 = 1 ∧ 1 + ω + ω ^ 2 = 0 ∧ ω - ω ^ 2 = Complex.I * (Real.sqrt 3 : ℂ) := by
  intro ω
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul, show (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) =
      2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  have hω_val : ω = -1 / 2 + Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
    dsimp only [ω]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    have hcos : Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) = -1 / 2 := by
      rw [← Complex.ofReal_cos, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; push_cast; ring
    have hsin : Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) = (Real.sqrt 3 : ℂ) / 2 := by
      rw [← Complex.ofReal_sin, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]; push_cast; rfl
    rw [hcos, hsin]; ring
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hω2_val : ω ^ 2 = -1 / 2 - Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
    rw [hω_val]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * hsq3 + (3 / 4 : ℂ) * hI2
  refine ⟨hω3, ?_, ?_⟩
  · rw [hω2_val, hω_val]; ring
  · rw [hω2_val, hω_val]; ring

private lemma theta16_at_two_pi_div_three {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (2 * Real.pi * Complex.I * τ)
    jacobiThetaOneSine (2 * (Real.pi / 3)) (16 * τ) (by simp [hτ]) =
      (Real.sqrt 3 : ℂ) * q ^ 2 * P (q ^ 48) (q ^ 48) := by
  intro q
  have hτ16 : 0 < (16 * τ).im := by simp [hτ]
  have hq_norm : ‖q‖ < 1 := by
    dsimp only [q]; simpa using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  have hQ_norm : ‖q ^ 16‖ < 1 := norm_pow_lt hq_norm (by decide)
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  obtain ⟨hω3, hωsum, hωdiff⟩ := omega_props
  have hr : Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) = q ^ 2 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hQ : Complex.exp (2 * Real.pi * Complex.I * (16 * τ)) = q ^ 16 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have he1 : Complex.exp (Complex.I * (2 * (Real.pi / 3))) = ω := by
    dsimp only [ω]; congr 1; ring
  have he2 : Complex.exp (2 * Complex.I * (2 * (Real.pi / 3))) = ω ^ 2 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have he3 : Complex.exp (-(2 * Complex.I * (2 * (Real.pi / 3)))) = ω := by
    rw [Complex.exp_neg, he2, inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_right (by rw [← pow_succ', hω3])
  rw [jacobiThetaOneSine_eq_qPochhammer _ (16 * τ) hτ16, hr, hQ, he1, he2, he3,
    poch_succ ω (q ^ 16) hQ_norm]
  have hcube := poch_cube_root_prod hQ_norm hω3 hωsum (q ^ 16)
  have h48 : (q ^ 16) ^ 3 = q ^ 48 := by rw [← pow_mul]
  rw [h48] at hcube
  have hcomm1 : q ^ 16 * ω ^ 2 = ω ^ 2 * q ^ 16 := mul_comm _ _
  rw [hcomm1]
  calc
    -Complex.I * q ^ 2 * ω *
        (P (q ^ 16) (q ^ 16) * P (ω ^ 2 * q ^ 16) (q ^ 16) *
          ((1 - ω) * P (ω * q ^ 16) (q ^ 16)))
      = -Complex.I * q ^ 2 * (ω - ω ^ 2) *
          (P (q ^ 16) (q ^ 16) * P (ω * q ^ 16) (q ^ 16) * P (ω ^ 2 * q ^ 16) (q ^ 16)) := by
        ring
    _ = -Complex.I * q ^ 2 * (Complex.I * (Real.sqrt 3 : ℂ)) * P (q ^ 48) (q ^ 48) := by
        rw [hωdiff, hcube]
    _ = (Real.sqrt 3 : ℂ) * q ^ 2 * P (q ^ 48) (q ^ 48) := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -(Real.sqrt 3 : ℂ) * q ^ 2 * P (q ^ 48) (q ^ 48) * hI2

private lemma theta16_pi_div_three_pair {τ : ℂ} (hτ : 0 < τ.im) (c : ℕ) (hc1 : 1 ≤ c)
    (hc15 : c ≤ 15) :
    let q := Complex.exp (2 * Real.pi * Complex.I * τ)
    let θ : ℂ → ℂ := fun w => jacobiThetaOneSine w (16 * τ) (by simp [hτ])
    θ (Real.pi / 3 + (c : ℂ) * (Real.pi * τ)) * θ (Real.pi / 3 - (c : ℂ) * (Real.pi * τ)) =
      q ^ 4 * (q ^ c)⁻¹ * P (q ^ 16) (q ^ 16) ^ 2 *
        (P (q ^ (3 * c)) (q ^ 48) * P (q ^ (3 * (16 - c))) (q ^ 48)) /
          (P (q ^ c) (q ^ 16) * P (q ^ (16 - c)) (q ^ 16)) := by
  intro q θ
  have hτ16 : 0 < (16 * τ).im := by simp [hτ]
  have hq_norm : ‖q‖ < 1 := by
    dsimp only [q]; simpa using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  have hQ_norm : ‖q ^ 16‖ < 1 := norm_pow_lt hq_norm (by decide)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  set s : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hs2 : s ^ 2 = q := by
    dsimp only [s, q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  set u : ℂ := Complex.exp (Real.pi * Complex.I / 3)
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  obtain ⟨hω3, hωsum, _⟩ := omega_props
  have hu2 : u ^ 2 = ω := by
    dsimp only [u, ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hr : Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) = q ^ 2 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hQ : Complex.exp (2 * Real.pi * Complex.I * (16 * τ)) = q ^ 16 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hq16c : (q ^ c)⁻¹ * q ^ 16 = q ^ (16 - c) := by
    have h16 : q ^ (c + (16 - c)) = q ^ 16 := by rw [Nat.add_sub_cancel' (by omega : c ≤ 16)]
    rw [← h16, pow_add, inv_mul_cancel_left₀ (pow_ne_zero c hq0)]
  -- Evaluate θ(π/3 + c πτ).
  have hplus : θ (Real.pi / 3 + (c : ℂ) * (Real.pi * τ)) =
      Complex.I * q ^ 2 * u * ω ^ 2 * s⁻¹ ^ c *
        (P (q ^ 16) (q ^ 16) * P (ω * q ^ c) (q ^ 16) * P (ω ^ 2 * q ^ (16 - c)) (q ^ 16)) := by
    have he1 :
        Complex.exp (Complex.I * (Real.pi / 3 + (c : ℂ) * (Real.pi * τ))) = u * s ^ c := by
      dsimp only [u, s]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (2 * Complex.I * (Real.pi / 3 + (c : ℂ) * (Real.pi * τ))) =
        ω * q ^ c := by
      dsimp only [ω, q]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    have he3 : Complex.exp (-(2 * Complex.I * (Real.pi / 3 + (c : ℂ) * (Real.pi * τ)))) =
        ω ^ 2 * (q ^ c)⁻¹ := by
      rw [Complex.exp_neg, he2, mul_inv]
      have hωinv : ω⁻¹ = ω ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hω3])
      rw [hωinv]
    dsimp only [θ]
    rw [jacobiThetaOneSine_eq_qPochhammer _ (16 * τ) hτ16, hr, hQ, he1, he2, he3,
      poch_succ (ω ^ 2 * (q ^ c)⁻¹) (q ^ 16) hQ_norm,
      poch_succ (ω * q ^ c) (q ^ 16) hQ_norm]
    have h1' : ω ^ 2 * (q ^ c)⁻¹ * q ^ 16 = ω ^ 2 * q ^ (16 - c) := by rw [mul_assoc, hq16c]
    have h2' : q ^ 16 * (ω * q ^ c) = ω * q ^ c * q ^ 16 := mul_comm _ _
    have hsc : s ^ c * (1 - ω ^ 2 * (q ^ c)⁻¹) = -(ω ^ 2 * s⁻¹ ^ c) * (1 - ω * q ^ c) := by
      rw [← hs2, ← pow_mul, mul_comm 2 c, pow_mul, inv_pow]
      field_simp [pow_ne_zero c hs0]
      linear_combination -(s ^ c) ^ 2 * hω3
    rw [h1', h2']
    calc
      -Complex.I * q ^ 2 * (u * s ^ c) *
          (P (q ^ 16) (q ^ 16) * P (ω * q ^ c * q ^ 16) (q ^ 16) *
            ((1 - ω ^ 2 * (q ^ c)⁻¹) * P (ω ^ 2 * q ^ (16 - c)) (q ^ 16)))
        = -Complex.I * q ^ 2 * u * (s ^ c * (1 - ω ^ 2 * (q ^ c)⁻¹)) *
            (P (q ^ 16) (q ^ 16) * P (ω * q ^ c * q ^ 16) (q ^ 16) *
              P (ω ^ 2 * q ^ (16 - c)) (q ^ 16)) := by ring
      _ = _ := by rw [hsc]; ring
  -- Evaluate θ(π/3 - c πτ).
  have hminus : θ (Real.pi / 3 - (c : ℂ) * (Real.pi * τ)) =
      -Complex.I * q ^ 2 * u * s⁻¹ ^ c *
        (P (q ^ 16) (q ^ 16) * P (ω * q ^ (16 - c)) (q ^ 16) * P (ω ^ 2 * q ^ c) (q ^ 16)) := by
    have he1 : Complex.exp (Complex.I * (Real.pi / 3 - (c : ℂ) * (Real.pi * τ))) =
        u * s⁻¹ ^ c := by
      dsimp only [u, s]
      rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; ring
    have he2 : Complex.exp (2 * Complex.I * (Real.pi / 3 - (c : ℂ) * (Real.pi * τ))) =
        ω * (q ^ c)⁻¹ := by
      dsimp only [ω, q]
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; ring
    have he3 : Complex.exp (-(2 * Complex.I * (Real.pi / 3 - (c : ℂ) * (Real.pi * τ)))) =
        ω ^ 2 * q ^ c := by
      rw [Complex.exp_neg, he2, mul_inv, inv_inv]
      have hωinv : ω⁻¹ = ω ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hω3])
      rw [hωinv]
    dsimp only [θ]
    rw [jacobiThetaOneSine_eq_qPochhammer _ (16 * τ) hτ16, hr, hQ, he1, he2, he3]
    have h1' : q ^ 16 * (ω * (q ^ c)⁻¹) = ω * q ^ (16 - c) := by
      rw [mul_left_comm, mul_comm (q ^ 16), hq16c]
    rw [h1']; ring
  -- Combine via `poch_cube_root_prod`.
  have hpc_ne : P (q ^ c) (q ^ 16) ≠ 0 := poch_ne_zero (norm_pow_lt hq_norm (by omega)) hQ_norm
  have hp16c_ne : P (q ^ (16 - c)) (q ^ 16) ≠ 0 :=
    poch_ne_zero (norm_pow_lt hq_norm (by omega)) hQ_norm
  have hcube1 : P (q ^ c) (q ^ 16) * P (ω * q ^ c) (q ^ 16) * P (ω ^ 2 * q ^ c) (q ^ 16) =
      P (q ^ (3 * c)) (q ^ 48) := by
    have h := poch_cube_root_prod hQ_norm hω3 hωsum (q ^ c)
    rw [← pow_mul, mul_comm c 3, ← pow_mul] at h
    exact h
  have hcube2 : P (q ^ (16 - c)) (q ^ 16) * P (ω * q ^ (16 - c)) (q ^ 16) *
      P (ω ^ 2 * q ^ (16 - c)) (q ^ 16) = P (q ^ (3 * (16 - c))) (q ^ 48) := by
    have h := poch_cube_root_prod hQ_norm hω3 hωsum (q ^ (16 - c))
    rw [← pow_mul, mul_comm (16 - c) 3, ← pow_mul] at h
    exact h
  have hs2c : (s⁻¹ ^ c) ^ 2 = (q ^ c)⁻¹ := by
    rw [← pow_mul, mul_comm c 2, pow_mul, inv_pow, hs2, inv_pow]
  rw [hplus, hminus]
  rw [eq_div_iff (mul_ne_zero hpc_ne hp16c_ne)]
  calc
    Complex.I * q ^ 2 * u * ω ^ 2 * s⁻¹ ^ c *
        (P (q ^ 16) (q ^ 16) * P (ω * q ^ c) (q ^ 16) * P (ω ^ 2 * q ^ (16 - c)) (q ^ 16)) *
      (-Complex.I * q ^ 2 * u * s⁻¹ ^ c *
        (P (q ^ 16) (q ^ 16) * P (ω * q ^ (16 - c)) (q ^ 16) * P (ω ^ 2 * q ^ c) (q ^ 16))) *
      (P (q ^ c) (q ^ 16) * P (q ^ (16 - c)) (q ^ 16))
      = (-Complex.I ^ 2) * q ^ 4 * (u ^ 2 * ω ^ 2) * (s⁻¹ ^ c) ^ 2 * P (q ^ 16) (q ^ 16) ^ 2 *
          ((P (q ^ c) (q ^ 16) * P (ω * q ^ c) (q ^ 16) * P (ω ^ 2 * q ^ c) (q ^ 16)) *
            (P (q ^ (16 - c)) (q ^ 16) * P (ω * q ^ (16 - c)) (q ^ 16) *
              P (ω ^ 2 * q ^ (16 - c)) (q ^ 16))) := by ring
    _ = q ^ 4 * (q ^ c)⁻¹ * P (q ^ 16) (q ^ 16) ^ 2 *
          (P (q ^ (3 * c)) (q ^ 48) * P (q ^ (3 * (16 - c))) (q ^ 48)) := by
        rw [Complex.I_sq, hu2, show ω * ω ^ 2 = ω ^ 3 by ring, hω3, hs2c, hcube1, hcube2]
        ring

private lemma legendre_three_of_pair {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (a b : ℕ) (hpair : (a = 1 ∧ b = 7) ∨ (a = 3 ∧ b = 5)) :
    (∑' n : ℕ, (jacobiSym ((n : ℤ) + 1) 3 : ℂ) *
        (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
          q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
          (1 - q ^ (16 * (n + 1)))) =
      q ^ a * P (q ^ 8) (q ^ 8) ^ 2 * P (q ^ 48) (q ^ 48) *
          (P (q ^ (b - a)) (q ^ 16) * P (q ^ (16 - (b - a))) (q ^ 16)) *
          (P (q ^ a) (q ^ 16) * P (q ^ b) (q ^ 16) *
            P (q ^ (16 - b)) (q ^ 16) * P (q ^ (16 - a)) (q ^ 16)) /
        (P (q ^ 16) (q ^ 16) *
          (P (q ^ (3 * a)) (q ^ 48) * P (q ^ (3 * b)) (q ^ 48) *
            P (q ^ (3 * (16 - b))) (q ^ 48) * P (q ^ (3 * (16 - a))) (q ^ 48))) := by
  have ha1 : 1 ≤ a := by omega
  have hab : a < b := by omega
  have hb7 : b ≤ 7 := by omega
  have hab8 : a + b = 8 := by omega
  obtain ⟨τ, hτ, hq_eq⟩ := exists_tau_of_norm_lt_one hq hq0
  have hτ16 : 0 < (16 * τ).im := by simp [hτ]
  set θ : ℂ → ℂ := fun w => jacobiThetaOneSine w (16 * τ) hτ16
  set πτ : ℂ := Real.pi * τ
  have hz : |(Real.pi / 3 : ℂ).im| < Real.pi * τ.im := by
    have hre : ((Real.pi / 3 : ℂ)).im = 0 := by
      rw [show (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_im]
    rw [hre, abs_zero]
    exact mul_pos Real.pi_pos hτ
  have hm := lambert_order_sixteen_sine_eq_jacobiThetaOne τ (Real.pi / 3) hτ hz
  dsimp only at hm
  have hpair_eq : (∑' n : ℕ,
      (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
        q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
        (1 - q ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * (Real.pi / 3))) =
      -(deriv θ 0 * θ (8 * πτ) * θ (((b : ℂ) - (a : ℂ)) * πτ) * θ (2 * (Real.pi / 3))) /
        (4 * θ (Real.pi / 3 + (a : ℂ) * πτ) * θ (Real.pi / 3 - (a : ℂ) * πτ) *
          θ (Real.pi / 3 + (b : ℂ) * πτ) * θ (Real.pi / 3 - (b : ℂ) * πτ)) := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1' := hm.1
      rw [hq_eq] at h1'
      simpa only [one_mul, Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub,
        show (7 : ℂ) - 1 = 6 by norm_num] using h1'
    · have h2' := hm.2
      rw [hq_eq] at h2'
      simp only [Nat.cast_ofNat, Nat.reduceSub, show (5 : ℂ) - 3 = 2 by norm_num]
      convert h2' using 1
      ring
  have hlhs : (∑' n : ℕ,
      (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
        q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
        (1 - q ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * (Real.pi / 3))) =
      ((Real.sqrt 3 : ℂ) / 2) * ∑' n : ℕ, (jacobiSym ((n : ℤ) + 1) 3 : ℂ) *
        (q ^ (a * (n + 1)) - q ^ (b * (n + 1)) -
          q ^ ((16 - b) * (n + 1)) + q ^ ((16 - a) * (n + 1))) /
          (1 - q ^ (16 * (n + 1))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [sin_two_mul_pi_div_three_eq_jacobiSym n]
    ring
  rw [hlhs] at hpair_eq
  have hsq3_ne : ((Real.sqrt 3 : ℂ) / 2) ≠ 0 := by
    have : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr this) two_ne_zero
  -- Substitute explicit q-Pochhammer values into RHS.
  have hd0_val : deriv θ 0 = 2 * q ^ 2 * P (q ^ 16) (q ^ 16) ^ 3 := by
    have h1' := (hasDerivAt_jacobiThetaOneSine_zero (16 * τ) hτ16).deriv
    have hr : Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) = q ^ 2 := by
      rw [← hq_eq, ← Complex.exp_nat_mul]; congr 1; ring
    have hQ : Complex.exp (2 * Real.pi * Complex.I * (16 * τ)) = q ^ 16 := by
      rw [← hq_eq, ← Complex.exp_nat_mul]; congr 1; ring
    rw [hr, hQ] at h1'
    exact h1'
  set s : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  have hs2 : s ^ 2 = q := by
    dsimp only [s]; rw [← hq_eq, ← Complex.exp_nat_mul]; congr 1; ring
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hθ8 :
      θ (8 * πτ) = Complex.I * q⁻¹ ^ 2 * (P (q ^ 8) (q ^ 8) ^ 2 / P (q ^ 16) (q ^ 16)) := by
    simpa only [θ, πτ, hq_eq] using theta16_at_eight hτ
  have hθba : θ (((b : ℂ) - (a : ℂ)) * πτ) =
      Complex.I * q ^ 2 * s⁻¹ ^ (b - a) *
        (P (q ^ 16) (q ^ 16) * P (q ^ (b - a)) (q ^ 16) * P (q ^ (16 - (b - a))) (q ^ 16)) := by
    have hba_cast : ((b : ℂ) - (a : ℂ)) = ((b - a : ℕ) : ℂ) := by rw [Nat.cast_sub hab.le]
    rw [hba_cast]
    simpa only [θ, πτ, hq_eq] using theta16_at_c_pi_tau hτ (b - a) (by omega)
  have hθ2 : θ (2 * (Real.pi / 3)) = (Real.sqrt 3 : ℂ) * q ^ 2 * P (q ^ 48) (q ^ 48) := by
    simpa only [θ, hq_eq] using theta16_at_two_pi_div_three hτ
  have hpa := theta16_pi_div_three_pair hτ a ha1 (by omega)
  have hpb := theta16_pi_div_three_pair hτ b (by omega) (by omega)
  dsimp only at hpa hpb
  rw [hq_eq] at hpa hpb
  have hden_eq : 4 * θ (Real.pi / 3 + (a : ℂ) * πτ) * θ (Real.pi / 3 - (a : ℂ) * πτ) *
      θ (Real.pi / 3 + (b : ℂ) * πτ) * θ (Real.pi / 3 - (b : ℂ) * πτ) =
      4 * (θ (Real.pi / 3 + (a : ℂ) * πτ) * θ (Real.pi / 3 - (a : ℂ) * πτ)) *
        (θ (Real.pi / 3 + (b : ℂ) * πτ) * θ (Real.pi / 3 - (b : ℂ) * πτ)) := by ring
  have h16_lt : ‖q ^ 16‖ < 1 := norm_pow_lt hq (by decide)
  have h48_lt : ‖q ^ 48‖ < 1 := norm_pow_lt hq (by decide)
  have h16_ne : P (q ^ 16) (q ^ 16) ≠ 0 := poch_ne_zero h16_lt h16_lt
  have hpa_ne : P (q ^ a) (q ^ 16) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by omega)) h16_lt
  have hpb_ne : P (q ^ b) (q ^ 16) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by omega)) h16_lt
  have hp16a_ne : P (q ^ (16 - a)) (q ^ 16) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by omega)) h16_lt
  have hp16b_ne : P (q ^ (16 - b)) (q ^ 16) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by omega)) h16_lt
  have hp3a_ne : P (q ^ (3 * a)) (q ^ 48) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by omega)) h48_lt
  have hp3b_ne : P (q ^ (3 * b)) (q ^ 48) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by omega)) h48_lt
  have hp316a_ne : P (q ^ (3 * (16 - a))) (q ^ 48) ≠ 0 :=
    poch_ne_zero (norm_pow_lt hq (by omega)) h48_lt
  have hp316b_ne : P (q ^ (3 * (16 - b))) (q ^ 48) ≠ 0 :=
    poch_ne_zero (norm_pow_lt hq (by omega)) h48_lt
  have hqab : q ^ a * q ^ b = q ^ 8 := by rw [← pow_add, hab8]
  have hsba : q ^ 4 * s⁻¹ ^ (b - a) = q ^ a := by
    have hexp : b - a + 2 * a = 8 := by omega
    have h1' : s ^ (b - a) * q ^ a = q ^ 4 := by
      rw [← hs2, ← pow_mul, ← pow_add, hexp, show (8 : ℕ) = 2 * 4 by decide, pow_mul]
    rw [← h1', inv_pow]
    field_simp [pow_ne_zero (b - a) hs0]
  have hnum_simp : -(deriv θ 0 * θ (8 * πτ) * θ (((b : ℂ) - (a : ℂ)) * πτ) *
      θ (2 * (Real.pi / 3))) =
      2 * (Real.sqrt 3 : ℂ) * q ^ a * P (q ^ 16) (q ^ 16) ^ 3 * P (q ^ 8) (q ^ 8) ^ 2 *
        P (q ^ 48) (q ^ 48) * P (q ^ (b - a)) (q ^ 16) * P (q ^ (16 - (b - a))) (q ^ 16) := by
    rw [hd0_val, hθ8, hθba, hθ2]
    have h1' : q ^ 2 * q⁻¹ ^ 2 = 1 := by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hq0)]
    have h2' : q ^ 2 * q ^ 2 * s⁻¹ ^ (b - a) = q ^ a := by
      rw [← pow_add, show 2 + 2 = 4 by decide, hsba]
    have h3' : P (q ^ 16) (q ^ 16) ^ 3 * (P (q ^ 8) (q ^ 8) ^ 2 / P (q ^ 16) (q ^ 16)) *
        P (q ^ 16) (q ^ 16) = P (q ^ 16) (q ^ 16) ^ 3 * P (q ^ 8) (q ^ 8) ^ 2 := by
      field_simp [h16_ne]
    calc
      -(2 * q ^ 2 * P (q ^ 16) (q ^ 16) ^ 3 *
          (Complex.I * q⁻¹ ^ 2 * (P (q ^ 8) (q ^ 8) ^ 2 / P (q ^ 16) (q ^ 16))) *
          (Complex.I * q ^ 2 * s⁻¹ ^ (b - a) *
            (P (q ^ 16) (q ^ 16) * P (q ^ (b - a)) (q ^ 16) * P (q ^ (16 - (b - a))) (q ^ 16))) *
          ((Real.sqrt 3 : ℂ) * q ^ 2 * P (q ^ 48) (q ^ 48)))
        = (-Complex.I ^ 2) * 2 * (Real.sqrt 3 : ℂ) * (q ^ 2 * q⁻¹ ^ 2) *
            (q ^ 2 * q ^ 2 * s⁻¹ ^ (b - a)) *
            (P (q ^ 16) (q ^ 16) ^ 3 * (P (q ^ 8) (q ^ 8) ^ 2 / P (q ^ 16) (q ^ 16)) *
              P (q ^ 16) (q ^ 16)) *
            P (q ^ 48) (q ^ 48) * P (q ^ (b - a)) (q ^ 16) * P (q ^ (16 - (b - a))) (q ^ 16) := by
          ring
      _ = _ := by rw [Complex.I_sq, h1', h2', h3']; ring
  have hden_simp : 4 * θ (Real.pi / 3 + (a : ℂ) * πτ) * θ (Real.pi / 3 - (a : ℂ) * πτ) *
      θ (Real.pi / 3 + (b : ℂ) * πτ) * θ (Real.pi / 3 - (b : ℂ) * πτ) =
      4 * P (q ^ 16) (q ^ 16) ^ 4 *
        (P (q ^ (3 * a)) (q ^ 48) * P (q ^ (3 * b)) (q ^ 48) *
          P (q ^ (3 * (16 - b))) (q ^ 48) * P (q ^ (3 * (16 - a))) (q ^ 48)) /
        (P (q ^ a) (q ^ 16) * P (q ^ b) (q ^ 16) *
          P (q ^ (16 - b)) (q ^ 16) * P (q ^ (16 - a)) (q ^ 16)) := by
    rw [hden_eq, hpa, hpb]
    have hq8 : q ^ 4 * (q ^ a)⁻¹ * (q ^ 4 * (q ^ b)⁻¹) = 1 := by
      have : (q ^ a)⁻¹ * (q ^ b)⁻¹ = (q ^ 8)⁻¹ := by rw [← mul_inv, hqab]
      calc
        q ^ 4 * (q ^ a)⁻¹ * (q ^ 4 * (q ^ b)⁻¹)
          = (q ^ 4 * q ^ 4) * ((q ^ a)⁻¹ * (q ^ b)⁻¹) := by ring
        _ = q ^ 8 * (q ^ 8)⁻¹ := by rw [← pow_add, this]
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero 8 hq0)
    rw [← mul_div_assoc (4 : ℂ), div_mul_div_comm]
    congr 1
    · calc
        4 * (q ^ 4 * (q ^ a)⁻¹ * P (q ^ 16) (q ^ 16) ^ 2 *
              (P (q ^ (3 * a)) (q ^ 48) * P (q ^ (3 * (16 - a))) (q ^ 48))) *
            (q ^ 4 * (q ^ b)⁻¹ * P (q ^ 16) (q ^ 16) ^ 2 *
              (P (q ^ (3 * b)) (q ^ 48) * P (q ^ (3 * (16 - b))) (q ^ 48)))
          = 4 * (q ^ 4 * (q ^ a)⁻¹ * (q ^ 4 * (q ^ b)⁻¹)) * P (q ^ 16) (q ^ 16) ^ 4 *
              (P (q ^ (3 * a)) (q ^ 48) * P (q ^ (3 * b)) (q ^ 48) *
                P (q ^ (3 * (16 - b))) (q ^ 48) * P (q ^ (3 * (16 - a))) (q ^ 48)) := by ring
        _ = _ := by rw [hq8]; ring
    · ring
  apply mul_left_cancel₀ hsq3_ne
  rw [hpair_eq, hnum_simp, hden_simp]
  field_simp [h16_ne, hpa_ne, hpb_ne, hp16a_ne, hp16b_ne, hp3a_ne, hp3b_ne, hp316a_ne, hp316b_ne]
  ring

end ramanujanOrderSixteen_corollaries

/-- **Lambert series of order sixteen twisted by the Legendre symbol modulo $3$.** Write
$(a; q)_\infty = \prod_{n \ge 0} (1 - a q^n)$,
$(a_1, \dots, a_k; q)_\infty = (a_1; q)_\infty \cdots (a_k; q)_\infty$ and
$f_k = (q^k; q^k)_\infty$, and let $\left(\frac{n}{3}\right)$ be the Legendre symbol modulo $3$.
For every complex number $q$ with $|q| < 1$,
$$\sum_{n \ge 1} \left(\frac{n}{3}\right) \frac{q^n - q^{7n} - q^{9n} + q^{15n}}{1 - q^{16n}} =
\frac{q f_8^2 f_{48} (q^6, q^{10}; q^{16})_\infty (q, q^7, q^9, q^{15}; q^{16})_\infty}
{f_{16} (q^3, q^{21}, q^{27}, q^{45}; q^{48})_\infty}$$
and
$$\sum_{n \ge 1} \left(\frac{n}{3}\right) \frac{q^{3n} - q^{5n} - q^{11n} + q^{13n}}{1 - q^{16n}} =
\frac{q^3 f_8^2 f_{48} (q^2, q^{14}; q^{16})_\infty (q^3, q^5, q^{11}, q^{13}; q^{16})_\infty}
{f_{16} (q^9, q^{15}, q^{33}, q^{39}; q^{48})_\infty}.$$

Source: A. Vanitha, Nasser Abdo Saeed Bulkhali, and M. P. Chaudhary, *On a Ramanujan’s
Continued Fraction of Order Sixteen and New Eisenstein Series Identities*, INTEGERS 25 (2025),
Article A16, Theorem 4, Equations (64)-(65) (`integers-2025-A16-thm-4`). -/
public theorem lambert_order_sixteen_legendre_three (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (jacobiSym ((n : ℤ) + 1) 3 : ℂ) *
        (q ^ (n + 1) - q ^ (7 * (n + 1)) - q ^ (9 * (n + 1)) + q ^ (15 * (n + 1))) /
          (1 - q ^ (16 * (n + 1)))) =
      q * qPochhammerInfRaw (q ^ 8) (q ^ 8) ^ 2 * qPochhammerInfRaw (q ^ 48) (q ^ 48) *
          (qPochhammerInfRaw (q ^ 6) (q ^ 16) * qPochhammerInfRaw (q ^ 10) (q ^ 16)) *
          (qPochhammerInfRaw q (q ^ 16) * qPochhammerInfRaw (q ^ 7) (q ^ 16) *
            qPochhammerInfRaw (q ^ 9) (q ^ 16) * qPochhammerInfRaw (q ^ 15) (q ^ 16)) /
        (qPochhammerInfRaw (q ^ 16) (q ^ 16) *
          (qPochhammerInfRaw (q ^ 3) (q ^ 48) * qPochhammerInfRaw (q ^ 21) (q ^ 48) *
            qPochhammerInfRaw (q ^ 27) (q ^ 48) * qPochhammerInfRaw (q ^ 45) (q ^ 48))) ∧
    (∑' n : ℕ, (jacobiSym ((n : ℤ) + 1) 3 : ℂ) *
        (q ^ (3 * (n + 1)) - q ^ (5 * (n + 1)) - q ^ (11 * (n + 1)) + q ^ (13 * (n + 1))) /
          (1 - q ^ (16 * (n + 1)))) =
      q ^ 3 * qPochhammerInfRaw (q ^ 8) (q ^ 8) ^ 2 * qPochhammerInfRaw (q ^ 48) (q ^ 48) *
          (qPochhammerInfRaw (q ^ 2) (q ^ 16) * qPochhammerInfRaw (q ^ 14) (q ^ 16)) *
          (qPochhammerInfRaw (q ^ 3) (q ^ 16) * qPochhammerInfRaw (q ^ 5) (q ^ 16) *
            qPochhammerInfRaw (q ^ 11) (q ^ 16) * qPochhammerInfRaw (q ^ 13) (q ^ 16)) /
        (qPochhammerInfRaw (q ^ 16) (q ^ 16) *
          (qPochhammerInfRaw (q ^ 9) (q ^ 48) * qPochhammerInfRaw (q ^ 15) (q ^ 48) *
            qPochhammerInfRaw (q ^ 33) (q ^ 48) * qPochhammerInfRaw (q ^ 39) (q ^ 48))) := by
  by_cases hq0 : q = 0
  · subst q
    simp [zero_pow (Nat.succ_ne_zero _)]
  · constructor
    · have h1 := legendre_three_of_pair hq hq0 1 7 (Or.inl ⟨rfl, rfl⟩)
      simpa only [one_mul, pow_one, Nat.reduceSub, Nat.reduceMul] using h1
    · have h2 := legendre_three_of_pair hq hq0 3 5 (Or.inr ⟨rfl, rfl⟩)
      simpa only [Nat.reduceSub, Nat.reduceMul] using h2

/-! #### Theorem 3: `lambert_odd_order_sixteen_eq_continuedFraction` -/

namespace ramanujanOrderSixteen_corollaries

local notation "P" => qPochhammerInfRaw
local notation "θr" => ramanujanThetaRaw

private lemma poch_sum_sq_entry30 {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ)
    (hk : k ≤ 3) :
    P (-q ^ (2 * k)) (q ^ 16) * P (-q ^ (16 - 2 * k)) (q ^ 16) * P (q ^ 8) (q ^ 8) ^ 2 =
      P (q ^ 32) (q ^ 32) ^ 2 *
        (P (q ^ (8 + 2 * k)) (q ^ 32) ^ 2 * P (q ^ (24 - 2 * k)) (q ^ 32) ^ 2 +
          q ^ (2 * k) * P (q ^ (8 - 2 * k)) (q ^ 32) ^ 2 * P (q ^ (24 + 2 * k)) (q ^ 32) ^ 2) := by
  set x : ℂ := Complex.I * q ^ k
  set y : ℂ := -Complex.I * q ^ (8 - k)
  have hx0 : x ≠ 0 := mul_ne_zero Complex.I_ne_zero (pow_ne_zero k hq0)
  have hxy : x * y = q ^ 8 := by
    dsimp only [x, y]
    calc
      Complex.I * q ^ k * (-Complex.I * q ^ (8 - k))
        = (-Complex.I ^ 2) * (q ^ k * q ^ (8 - k)) := by ring
      _ = q ^ (k + (8 - k)) := by rw [Complex.I_sq, ← pow_add]; ring
      _ = q ^ 8 := by rw [Nat.add_sub_cancel' (by omega : k ≤ 8)]
  have h8_norm : ‖q ^ 8‖ < 1 := norm_pow_lt hq (by decide)
  have h32_norm : ‖q ^ 32‖ < 1 := norm_pow_lt hq (by decide)
  have hxy_norm : ‖x * y‖ < 1 := by rwa [hxy]
  obtain ⟨_, hadd, hsub⟩ := ramanujanTheta_entry30 x y hxy_norm
  have hsub' := hsub hx0
  have hprod : θr x y * θr (-x) (-y) =
      θr (x ^ 3 * y) (x * y ^ 3) ^ 2 - (x * θr (y / x) (x ^ 5 * y ^ 3)) ^ 2 := by
    linear_combination (1 / 4 : ℂ) * (θr x y + θr (-x) (-y) + 2 * θr (x ^ 3 * y) (x * y ^ 3)) *
      hadd - (1 / 4 : ℂ) * (θr x y - θr (-x) (-y) + 2 * x * θr (y / x) (x ^ 5 * y ^ 3)) * hsub'
  -- Express LHS as `q`-Pochhammer products via Jacobi triple product + `poch_pair`.
  have hlhs : θr x y * θr (-x) (-y) =
      P (-q ^ (2 * k)) (q ^ 16) * P (-q ^ (16 - 2 * k)) (q ^ 16) * P (q ^ 8) (q ^ 8) ^ 2 := by
    have h1 := ramanujanThetaRaw_eq_qPochhammerInfRaw (a := x) (b := y) hxy_norm
    have h2 := ramanujanThetaRaw_eq_qPochhammerInfRaw (a := -x) (b := -y)
      (by simpa only [neg_mul_neg] using hxy_norm)
    rw [h1, h2, neg_mul_neg, hxy, neg_neg, neg_neg]
    have hp1 : P (-x) (q ^ 8) * P x (q ^ 8) = P (-q ^ (2 * k)) (q ^ 16) := by
      rw [mul_comm, poch_pair h8_norm x]
      have hx2 : x ^ 2 = -q ^ (2 * k) := by
        dsimp only [x]; rw [mul_pow, Complex.I_sq, ← pow_mul, mul_comm k 2]; ring
      have h82 : (q ^ 8) ^ 2 = q ^ 16 := by rw [← pow_mul]
      rw [hx2, h82]
    have hp2 : P (-y) (q ^ 8) * P y (q ^ 8) = P (-q ^ (16 - 2 * k)) (q ^ 16) := by
      rw [mul_comm, poch_pair h8_norm y]
      have hy2 : y ^ 2 = -q ^ (16 - 2 * k) := by
        dsimp only [y]
        rw [mul_pow, neg_sq, Complex.I_sq, ← pow_mul, show (8 - k) * 2 = 16 - 2 * k by omega]
        ring
      have h82 : (q ^ 8) ^ 2 = q ^ 16 := by rw [← pow_mul]
      rw [hy2, h82]
    calc
      P (q ^ 8) (q ^ 8) * P (-x) (q ^ 8) * P (-y) (q ^ 8) *
          (P (q ^ 8) (q ^ 8) * P x (q ^ 8) * P y (q ^ 8))
        = (P (-x) (q ^ 8) * P x (q ^ 8)) * (P (-y) (q ^ 8) * P y (q ^ 8)) *
            P (q ^ 8) (q ^ 8) ^ 2 := by ring
      _ = _ := by rw [hp1, hp2]
  -- Evaluate the two terms on the RHS.
  have hx3y : x ^ 3 * y = -q ^ (8 + 2 * k) := by
    dsimp only [x, y]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    calc
      (Complex.I * q ^ k) ^ 3 * (-Complex.I * q ^ (8 - k))
        = (Complex.I ^ 3 * (-Complex.I)) * (q ^ (3 * k) * q ^ (8 - k)) := by
          rw [mul_pow, ← pow_mul, mul_comm k 3]; ring
      _ = -(q ^ (3 * k + (8 - k))) := by rw [hI3, ← pow_add]; simp
      _ = -q ^ (8 + 2 * k) := by rw [show 3 * k + (8 - k) = 8 + 2 * k by omega]
  have hxy3 : x * y ^ 3 = -q ^ (24 - 2 * k) := by
    dsimp only [x, y]
    have hI3 : (-Complex.I) ^ 3 = Complex.I := by
      rw [pow_succ, pow_two]; simp
    calc
      (Complex.I * q ^ k) * (-Complex.I * q ^ (8 - k)) ^ 3
        = (Complex.I * (-Complex.I) ^ 3) * (q ^ k * q ^ (3 * (8 - k))) := by
          rw [mul_pow, ← pow_mul, mul_comm (8 - k) 3]; ring
      _ = -(q ^ (k + 3 * (8 - k))) := by rw [hI3, ← pow_add]; simp
      _ = -q ^ (24 - 2 * k) := by rw [show k + 3 * (8 - k) = 24 - 2 * k by omega]
  have hA : θr (x ^ 3 * y) (x * y ^ 3) =
      P (q ^ (8 + 2 * k)) (q ^ 32) * P (q ^ (24 - 2 * k)) (q ^ 32) * P (q ^ 32) (q ^ 32) := by
    rw [hx3y, hxy3]
    have hp : (-q ^ (8 + 2 * k)) * (-q ^ (24 - 2 * k)) = q ^ 32 := by
      rw [neg_mul_neg, ← pow_add, show 8 + 2 * k + (24 - 2 * k) = 32 by omega]
    have h := ramanujanThetaRaw_eq_qPochhammerInfRaw (a := -q ^ (8 + 2 * k))
      (b := -q ^ (24 - 2 * k)) (by rwa [hp])
    rw [hp, neg_neg, neg_neg] at h
    rw [h]; ring
  have hyx : y / x = -q ^ (8 - 2 * k) := by
    dsimp only [x, y]
    have h8k : q ^ (8 - k) = q ^ k * q ^ (8 - 2 * k) := by
      rw [← pow_add, show k + (8 - 2 * k) = 8 - k by omega]
    rw [h8k]
    field_simp [Complex.I_ne_zero, pow_ne_zero k hq0]
  have hx5y3 : x ^ 5 * y ^ 3 = -q ^ (24 + 2 * k) := by
    dsimp only [x, y]
    have hI5 : Complex.I ^ 5 = Complex.I := by
      rw [show (5 : ℕ) = 2 * 2 + 1 by decide, pow_succ, pow_mul, Complex.I_sq]; norm_num
    have hI3 : (-Complex.I) ^ 3 = Complex.I := by
      rw [pow_succ, pow_two]; simp
    calc
      (Complex.I * q ^ k) ^ 5 * (-Complex.I * q ^ (8 - k)) ^ 3
        = (Complex.I ^ 5 * (-Complex.I) ^ 3) * (q ^ (5 * k) * q ^ (3 * (8 - k))) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 5, mul_comm (8 - k) 3]; ring
      _ = -(q ^ (5 * k + 3 * (8 - k))) := by rw [hI5, hI3, ← pow_add]; simp
      _ = -q ^ (24 + 2 * k) := by rw [show 5 * k + 3 * (8 - k) = 24 + 2 * k by omega]
  have hB : θr (y / x) (x ^ 5 * y ^ 3) =
      P (q ^ (8 - 2 * k)) (q ^ 32) * P (q ^ (24 + 2 * k)) (q ^ 32) * P (q ^ 32) (q ^ 32) := by
    rw [hyx, hx5y3]
    have hp : (-q ^ (8 - 2 * k)) * (-q ^ (24 + 2 * k)) = q ^ 32 := by
      rw [neg_mul_neg, ← pow_add, show 8 - 2 * k + (24 + 2 * k) = 32 by omega]
    have h := ramanujanThetaRaw_eq_qPochhammerInfRaw (a := -q ^ (8 - 2 * k))
      (b := -q ^ (24 + 2 * k)) (by rwa [hp])
    rw [hp, neg_neg, neg_neg] at h
    rw [h]; ring
  have hx2 : x ^ 2 = -q ^ (2 * k) := by
    dsimp only [x]; rw [mul_pow, Complex.I_sq, ← pow_mul, mul_comm k 2]; ring
  rw [← hlhs, hprod, hA, hB, mul_pow, mul_pow, mul_pow, hx2]
  ring

private lemma theta16_at_pi_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (2 * Real.pi * Complex.I * τ)
    jacobiThetaOneSine (2 * (Real.pi / 4)) (16 * τ) (by simp [hτ]) =
      2 * q ^ 2 * (P (q ^ 32) (q ^ 32) ^ 2 / P (q ^ 16) (q ^ 16)) := by
  intro q
  have hτ16 : 0 < (16 * τ).im := by simp [hτ]
  have hq_norm : ‖q‖ < 1 := by
    dsimp only [q]; simpa using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  have hQ_norm : ‖q ^ 16‖ < 1 := norm_pow_lt hq_norm (by decide)
  have h16_ne : P (q ^ 16) (q ^ 16) ≠ 0 := poch_ne_zero hQ_norm hQ_norm
  have hr : Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) = q ^ 2 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hQ : Complex.exp (2 * Real.pi * Complex.I * (16 * τ)) = q ^ 16 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have he1 : Complex.exp (Complex.I * (2 * (Real.pi / 4))) = Complex.I := by
    rw [show Complex.I * (2 * ((Real.pi : ℂ) / 4)) = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have he2 : Complex.exp (2 * Complex.I * (2 * (Real.pi / 4))) = -1 := by
    rw [show 2 * Complex.I * (2 * ((Real.pi : ℂ) / 4)) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have he3 : Complex.exp (-(2 * Complex.I * (2 * (Real.pi / 4)))) = -1 := by
    rw [Complex.exp_neg, he2, inv_neg, inv_one]
  rw [jacobiThetaOneSine_eq_qPochhammer _ (16 * τ) hτ16, hr, hQ, he1, he2, he3,
    poch_succ (-1 : ℂ) (q ^ 16) hQ_norm]
  have hpair := poch_pair hQ_norm (q ^ 16)
  have h32 : (q ^ 16) ^ 2 = q ^ 32 := by rw [← pow_mul]
  rw [h32] at hpair
  have hcomm : q ^ 16 * (-1 : ℂ) = -q ^ 16 := by ring
  have hcomm2 : (-1 : ℂ) * q ^ 16 = -q ^ 16 := by ring
  rw [hcomm, hcomm2, ← mul_div_assoc, eq_div_iff h16_ne]
  calc
    -Complex.I * q ^ 2 * Complex.I *
        (P (q ^ 16) (q ^ 16) * P (-q ^ 16) (q ^ 16) * ((1 - -1) * P (-q ^ 16) (q ^ 16))) *
        P (q ^ 16) (q ^ 16)
      = (-Complex.I ^ 2) * 2 * q ^ 2 * (P (q ^ 16) (q ^ 16) * P (-q ^ 16) (q ^ 16)) ^ 2 := by ring
    _ = 2 * q ^ 2 * P (q ^ 32) (q ^ 32) ^ 2 := by rw [Complex.I_sq, hpair]; ring

private lemma theta16_pi_div_four_pair {τ : ℂ} (hτ : 0 < τ.im) (c : ℕ) (hc1 : 1 ≤ c)
    (hc15 : c ≤ 15) :
    let q' := Complex.exp (2 * Real.pi * Complex.I * τ)
    let θ : ℂ → ℂ := fun w => jacobiThetaOneSine w (16 * τ) (by simp [hτ])
    θ (Real.pi / 4 + (c : ℂ) * (Real.pi * τ)) * θ (Real.pi / 4 - (c : ℂ) * (Real.pi * τ)) =
      q' ^ 4 * (q' ^ c)⁻¹ * P (q' ^ 16) (q' ^ 16) ^ 2 *
        P (-q' ^ (2 * c)) (q' ^ 32) * P (-q' ^ (2 * (16 - c))) (q' ^ 32) := by
  intro q' θ
  have hτ16 : 0 < (16 * τ).im := by simp [hτ]
  have hq_norm : ‖q'‖ < 1 := by
    dsimp only [q']; simpa using norm_exp_pi_I_mul_lt hτ (c := 2) zero_lt_two
  have hQ_norm : ‖q' ^ 16‖ < 1 := norm_pow_lt hq_norm (by decide)
  have hq0 : q' ≠ 0 := Complex.exp_ne_zero _
  set s' : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  have hs0 : s' ≠ 0 := Complex.exp_ne_zero _
  have hs2 : s' ^ 2 = q' := by
    dsimp only [s', q']; rw [← Complex.exp_nat_mul]; congr 1; ring
  set v : ℂ := Complex.exp (Real.pi * Complex.I / 4)
  have hv2 : v ^ 2 = Complex.I := by
    dsimp only [v]
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * ((Real.pi : ℂ) * Complex.I / 4) =
      Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hr : Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) = q' ^ 2 := by
    dsimp only [q']; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hQ : Complex.exp (2 * Real.pi * Complex.I * (16 * τ)) = q' ^ 16 := by
    dsimp only [q']; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hq16c : (q' ^ c)⁻¹ * q' ^ 16 = q' ^ (16 - c) := by
    have h16 : q' ^ (c + (16 - c)) = q' ^ 16 := by rw [Nat.add_sub_cancel' (by omega : c ≤ 16)]
    rw [← h16, pow_add, inv_mul_cancel_left₀ (pow_ne_zero c hq0)]
  have hplus : θ (Real.pi / 4 + (c : ℂ) * (Real.pi * τ)) =
      q' ^ 2 * v * s'⁻¹ ^ c *
        (P (q' ^ 16) (q' ^ 16) * P (Complex.I * q' ^ c) (q' ^ 16) *
          P (-Complex.I * q' ^ (16 - c)) (q' ^ 16)) := by
    have he1 :
        Complex.exp (Complex.I * (Real.pi / 4 + (c : ℂ) * (Real.pi * τ))) = v * s' ^ c := by
      dsimp only [v, s']; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (2 * Complex.I * (Real.pi / 4 + (c : ℂ) * (Real.pi * τ))) =
        Complex.I * q' ^ c := by
      rw [show 2 * Complex.I * (Real.pi / 4 + (c : ℂ) * (Real.pi * τ)) =
        Real.pi / 2 * Complex.I + (c : ℕ) * (2 * Real.pi * Complex.I * τ) by ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_nat_mul]
    have he3 : Complex.exp (-(2 * Complex.I * (Real.pi / 4 + (c : ℂ) * (Real.pi * τ)))) =
        -Complex.I * (q' ^ c)⁻¹ := by
      rw [Complex.exp_neg, he2, mul_inv, Complex.inv_I]
    dsimp only [θ]
    rw [jacobiThetaOneSine_eq_qPochhammer _ (16 * τ) hτ16, hr, hQ, he1, he2, he3,
      poch_succ (-Complex.I * (q' ^ c)⁻¹) (q' ^ 16) hQ_norm,
      poch_succ (Complex.I * q' ^ c) (q' ^ 16) hQ_norm]
    have h1' : -Complex.I * (q' ^ c)⁻¹ * q' ^ 16 = -Complex.I * q' ^ (16 - c) := by
      rw [mul_assoc, hq16c]
    have h2' : q' ^ 16 * (Complex.I * q' ^ c) = Complex.I * q' ^ c * q' ^ 16 := mul_comm _ _
    have hsc : s' ^ c * (1 - -Complex.I * (q' ^ c)⁻¹) =
        Complex.I * s'⁻¹ ^ c * (1 - Complex.I * q' ^ c) := by
      rw [← hs2, ← pow_mul, mul_comm 2 c, pow_mul, inv_pow]
      field_simp [pow_ne_zero c hs0]
      linear_combination (s' ^ c) ^ 2 * Complex.I_sq
    rw [h1', h2']
    calc
      -Complex.I * q' ^ 2 * (v * s' ^ c) *
          (P (q' ^ 16) (q' ^ 16) * P (Complex.I * q' ^ c * q' ^ 16) (q' ^ 16) *
            ((1 - -Complex.I * (q' ^ c)⁻¹) * P (-Complex.I * q' ^ (16 - c)) (q' ^ 16)))
        = -Complex.I * q' ^ 2 * v * (s' ^ c * (1 - -Complex.I * (q' ^ c)⁻¹)) *
            (P (q' ^ 16) (q' ^ 16) * P (Complex.I * q' ^ c * q' ^ 16) (q' ^ 16) *
              P (-Complex.I * q' ^ (16 - c)) (q' ^ 16)) := by ring
      _ = (-Complex.I ^ 2) * q' ^ 2 * v * s'⁻¹ ^ c *
            (P (q' ^ 16) (q' ^ 16) * ((1 - Complex.I * q' ^ c) *
              P (Complex.I * q' ^ c * q' ^ 16) (q' ^ 16)) *
              P (-Complex.I * q' ^ (16 - c)) (q' ^ 16)) := by rw [hsc]; ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hminus : θ (Real.pi / 4 - (c : ℂ) * (Real.pi * τ)) =
      -Complex.I * q' ^ 2 * v * s'⁻¹ ^ c *
        (P (q' ^ 16) (q' ^ 16) * P (Complex.I * q' ^ (16 - c)) (q' ^ 16) *
          P (-Complex.I * q' ^ c) (q' ^ 16)) := by
    have he1 : Complex.exp (Complex.I * (Real.pi / 4 - (c : ℂ) * (Real.pi * τ))) =
        v * s'⁻¹ ^ c := by
      dsimp only [v, s']
      rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; ring
    have he2 : Complex.exp (2 * Complex.I * (Real.pi / 4 - (c : ℂ) * (Real.pi * τ))) =
        Complex.I * (q' ^ c)⁻¹ := by
      rw [show 2 * Complex.I * (Real.pi / 4 - (c : ℂ) * (Real.pi * τ)) =
        Real.pi / 2 * Complex.I + -((c : ℕ) * (2 * Real.pi * Complex.I * τ)) by ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_neg, Complex.exp_nat_mul]
    have he3 : Complex.exp (-(2 * Complex.I * (Real.pi / 4 - (c : ℂ) * (Real.pi * τ)))) =
        -Complex.I * q' ^ c := by
      rw [Complex.exp_neg, he2, mul_inv, Complex.inv_I, inv_inv]
    dsimp only [θ]
    rw [jacobiThetaOneSine_eq_qPochhammer _ (16 * τ) hτ16, hr, hQ, he1, he2, he3]
    have h1' : q' ^ 16 * (Complex.I * (q' ^ c)⁻¹) = Complex.I * q' ^ (16 - c) := by
      rw [mul_left_comm, mul_comm (q' ^ 16), hq16c]
    rw [h1']; ring
  have hp1 : P (Complex.I * q' ^ c) (q' ^ 16) * P (-Complex.I * q' ^ c) (q' ^ 16) =
      P (-q' ^ (2 * c)) (q' ^ 32) := by
    have h := poch_pair hQ_norm (Complex.I * q' ^ c)
    rw [show -(Complex.I * q' ^ c) = -Complex.I * q' ^ c by ring, mul_pow, Complex.I_sq,
      ← pow_mul, mul_comm c 2, ← pow_mul] at h
    simpa only [neg_one_mul] using h
  have hp2 : P (Complex.I * q' ^ (16 - c)) (q' ^ 16) * P (-Complex.I * q' ^ (16 - c)) (q' ^ 16) =
      P (-q' ^ (2 * (16 - c))) (q' ^ 32) := by
    have h := poch_pair hQ_norm (Complex.I * q' ^ (16 - c))
    rw [show -(Complex.I * q' ^ (16 - c)) = -Complex.I * q' ^ (16 - c) by ring, mul_pow,
      Complex.I_sq, ← pow_mul, mul_comm (16 - c) 2, ← pow_mul] at h
    simpa only [neg_one_mul] using h
  have hs2c : (s'⁻¹ ^ c) ^ 2 = (q' ^ c)⁻¹ := by
    rw [← pow_mul, mul_comm c 2, pow_mul, inv_pow, hs2, inv_pow]
  rw [hplus, hminus]
  calc
    q' ^ 2 * v * s'⁻¹ ^ c *
        (P (q' ^ 16) (q' ^ 16) * P (Complex.I * q' ^ c) (q' ^ 16) *
          P (-Complex.I * q' ^ (16 - c)) (q' ^ 16)) *
      (-Complex.I * q' ^ 2 * v * s'⁻¹ ^ c *
        (P (q' ^ 16) (q' ^ 16) * P (Complex.I * q' ^ (16 - c)) (q' ^ 16) *
          P (-Complex.I * q' ^ c) (q' ^ 16)))
      = (-Complex.I * v ^ 2) * q' ^ 4 * (s'⁻¹ ^ c) ^ 2 * P (q' ^ 16) (q' ^ 16) ^ 2 *
          (P (Complex.I * q' ^ c) (q' ^ 16) * P (-Complex.I * q' ^ c) (q' ^ 16)) *
          (P (Complex.I * q' ^ (16 - c)) (q' ^ 16) * P (-Complex.I * q' ^ (16 - c)) (q' ^ 16)) := by
        ring
    _ = _ := by rw [hv2, show -Complex.I * Complex.I = -(Complex.I ^ 2) by ring, Complex.I_sq,
      hs2c, hp1, hp2]; ring

private lemma summable_odd_lambert {q : ℂ} (hq : ‖q‖ < 1) (c : ℕ) (hc : 1 ≤ c) :
    Summable (fun k : ℕ => q ^ (c * (2 * k + 1)) / (1 - q ^ (16 * (2 * k + 1)))) := by
  have h16 : ‖q ^ 16‖ < 1 := norm_pow_lt hq (by decide)
  have hq2 : ‖q‖ ^ 2 < 1 := by
    have := norm_pow_lt hq two_ne_zero
    simpa only [norm_pow] using this
  have hdom : Summable (fun k : ℕ => (‖q‖ / (1 - ‖q ^ 16‖)) * (‖q‖ ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hq2).mul_left _
  refine Summable.of_norm_bounded hdom fun k => ?_
  rw [norm_div, norm_pow]
  have hden : 1 - ‖q ^ 16‖ ≤ ‖1 - q ^ (16 * (2 * k + 1))‖ := by
    have h1' := norm_sub_norm_le (1 : ℂ) (q ^ (16 * (2 * k + 1)))
    rw [norm_one, pow_mul, norm_pow] at h1'
    have h2' : ‖q ^ 16‖ ^ (2 * k + 1) ≤ ‖q ^ 16‖ := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h16.le)
    rw [← pow_mul] at h1'
    linarith
  have hnum : ‖q‖ ^ (c * (2 * k + 1)) ≤ ‖q‖ * (‖q‖ ^ 2) ^ k := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (by nlinarith : 2 * k + 1 ≤ c * (2 * k + 1))
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) hnum (by linarith) hden

private lemma tsum_even_only_of_odd_zero (f : ℕ → ℂ) (hodd : ∀ k : ℕ, f (2 * k + 1) = 0) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, f (2 * k) := by
  have hsupp : Function.support f ⊆ Set.range (fun k : ℕ => 2 * k) := by
    intro n hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact ⟨k, rfl⟩
    · exact absurd (hodd k) hn
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let e : ℕ ≃ Set.range (fun k : ℕ => 2 * k) :=
    Equiv.ofInjective (fun k : ℕ => 2 * k) (fun _ _ h => Nat.mul_left_cancel two_pos h)
  exact (Equiv.tsum_eq e (fun x => f x)).symm

private lemma sin_add_nat_mul_pi (z : ℂ) (k : ℕ) :
    Complex.sin (z + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.sin z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Complex.sin_add_pi, ih, pow_succ]
    ring

private lemma sin_nat_succ_mul_pi_div_two (n : ℕ) :
    Complex.sin (2 * ((n : ℂ) + 1) * (Real.pi / 4)) =
      if Even n then (-1 : ℂ) ^ (n / 2) else 0 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hev : Even (2 * k) := ⟨k, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hev h), Nat.mul_div_right k two_pos]
    have harg : 2 * (((2 * k : ℕ) : ℂ) + 1) * (Real.pi / 4) =
        Real.pi / 2 + (k : ℂ) * Real.pi := by push_cast; ring
    rw [harg, sin_add_nat_mul_pi, Complex.sin_pi_div_two]
    ring
  · have hodd : ¬ Even (2 * k + 1) := by
      rintro ⟨m, hm⟩; omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hodd)]
    have harg : 2 * (((2 * k + 1 : ℕ) : ℂ) + 1) * (Real.pi / 4) =
        0 + ((k + 1 : ℕ) : ℂ) * Real.pi := by push_cast; ring
    rw [harg, sin_add_nat_mul_pi, Complex.sin_zero, mul_zero]

private lemma odd_lambert_of_pair {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    let E : ℂ := q ^ 4 * P (q ^ 32) (q ^ 32) ^ 4 / P (q ^ 16) (q ^ 16) ^ 2
    let I₁ : ℂ := q * (P (q ^ 6) (q ^ 32) * P (q ^ 26) (q ^ 32)) /
      (P (q ^ 10) (q ^ 32) * P (q ^ 22) (q ^ 32))
    let I₂ : ℂ := q ^ 3 * (P (q ^ 2) (q ^ 32) * P (q ^ 30) (q ^ 32)) /
      (P (q ^ 14) (q ^ 32) * P (q ^ 18) (q ^ 32))
    (∑' k : ℕ, (q ^ (3 * (2 * k + 1)) + q ^ (5 * (2 * k + 1))) / (1 - q ^ (16 * (2 * k + 1))) -
        ∑' k : ℕ, (q ^ (11 * (2 * k + 1)) + q ^ (13 * (2 * k + 1))) /
          (1 - q ^ (16 * (2 * k + 1)))) = E * (I₁ + 1 / I₁) ∧
    (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (7 * (2 * k + 1))) / (1 - q ^ (16 * (2 * k + 1))) -
        ∑' k : ℕ, (q ^ (9 * (2 * k + 1)) + q ^ (15 * (2 * k + 1))) /
          (1 - q ^ (16 * (2 * k + 1)))) = E * (I₂ + 1 / I₂) := by
  intro E I₁ I₂
  obtain ⟨τ₀, hτ₀, hq₀⟩ := exists_tau_of_norm_lt_one hq hq0
  set τ : ℂ := τ₀ + 1 / 4
  have hτ : 0 < τ.im := by
    have : τ.im = τ₀.im := by dsimp only [τ]; simp
    rw [this]; exact hτ₀
  have hτ16 : 0 < (16 * τ).im := by simp [hτ]
  set q' : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hq'_eq : q' = Complex.I * q := by
    dsimp only [q', τ]
    rw [mul_add, Complex.exp_add, hq₀,
      show 2 * (Real.pi : ℂ) * Complex.I * (1 / 4) = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I, mul_comm]
  have hq'2 : q' ^ 2 = -q ^ 2 := by rw [hq'_eq, mul_pow, Complex.I_sq]; ring
  have hq'4 : q' ^ 4 = q ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hq'2, neg_sq, ← pow_mul]
  have hq'8 : q' ^ 8 = q ^ 8 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, hq'4, ← pow_mul]
  have hq'16 : q' ^ 16 = q ^ 16 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, hq'8, ← pow_mul]
  have hq'32 : q' ^ 32 = q ^ 32 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul, hq'16, ← pow_mul]
  have hq'6 : q' ^ 6 = -q ^ 6 := by
    rw [show (6 : ℕ) = 4 + 2 by decide, pow_add, hq'4, hq'2]; ring
  have hq'10 : q' ^ 10 = -q ^ 10 := by
    rw [show (10 : ℕ) = 8 + 2 by decide, pow_add, hq'8, hq'2]; ring
  have hq'14 : q' ^ 14 = -q ^ 14 := by
    rw [show (14 : ℕ) = 8 + 6 by decide, pow_add, hq'8, hq'6]; ring
  have hq'18 : q' ^ 18 = -q ^ 18 := by
    rw [show (18 : ℕ) = 16 + 2 by decide, pow_add, hq'16, hq'2]; ring
  have hq'22 : q' ^ 22 = -q ^ 22 := by
    rw [show (22 : ℕ) = 16 + 6 by decide, pow_add, hq'16, hq'6]; ring
  have hq'26 : q' ^ 26 = -q ^ 26 := by
    rw [show (26 : ℕ) = 16 + 10 by decide, pow_add, hq'16, hq'10]; ring
  have hq'30 : q' ^ 30 = -q ^ 30 := by
    rw [show (30 : ℕ) = 16 + 14 by decide, pow_add, hq'16, hq'14]; ring
  have hz : |(Real.pi / 4 : ℂ).im| < Real.pi * τ.im := by
    have hre : ((Real.pi / 4 : ℂ)).im = 0 := by
      rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_im]
    rw [hre, abs_zero]
    exact mul_pos Real.pi_pos hτ
  have hm := lambert_order_sixteen_sine_eq_jacobiThetaOne τ (Real.pi / 4) hτ hz
  dsimp only at hm
  set θ : ℂ → ℂ := fun w => jacobiThetaOneSine w (16 * τ) hτ16
  set πτ : ℂ := Real.pi * τ
  set s' : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  have hs'2 : s' ^ 2 = q' := by
    dsimp only [s', q']; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hs'0 : s' ≠ 0 := Complex.exp_ne_zero _
  have hq'0 : q' ≠ 0 := Complex.exp_ne_zero _
  have hs'inv2 : s'⁻¹ ^ 2 = -Complex.I * q⁻¹ := by
    rw [inv_pow, hs'2, hq'_eq, mul_inv, Complex.inv_I]
  have hs'inv6 : s'⁻¹ ^ 6 = Complex.I * q⁻¹ ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hs'inv2, mul_pow,
      show (-Complex.I) ^ 3 = Complex.I by rw [pow_succ, pow_two]; simp]
  -- Evaluate common theta factors at τ and π/4.
  have hd0 : deriv θ 0 = -2 * q ^ 2 * P (q ^ 16) (q ^ 16) ^ 3 := by
    have h1' := (hasDerivAt_jacobiThetaOneSine_zero (16 * τ) hτ16).deriv
    have hr : Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) = q' ^ 2 := by
      dsimp only [q']; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hQ : Complex.exp (2 * Real.pi * Complex.I * (16 * τ)) = q' ^ 16 := by
      dsimp only [q']; rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hr, hQ, hq'2, hq'16] at h1'
    simpa only [mul_neg, neg_mul] using h1'
  have hθ8 :
      θ (8 * πτ) = -Complex.I * q⁻¹ ^ 2 * (P (q ^ 8) (q ^ 8) ^ 2 / P (q ^ 16) (q ^ 16)) := by
    have h := theta16_at_eight hτ
    dsimp only at h
    have hq'inv2 : q'⁻¹ ^ 2 = -q⁻¹ ^ 2 := by
      rw [inv_pow, hq'2, inv_neg, inv_pow]
    rw [hq'inv2, hq'8, hq'16] at h
    simpa only [θ, πτ, mul_neg, neg_mul] using h
  have hθ2 :
      θ (2 * (Real.pi / 4)) = -2 * q ^ 2 * (P (q ^ 32) (q ^ 32) ^ 2 / P (q ^ 16) (q ^ 16)) := by
    have h := theta16_at_pi_div_two hτ
    dsimp only at h
    rw [hq'2, hq'16, hq'32] at h
    simpa only [θ, mul_neg, neg_mul] using h
  have hθ6' : θ (6 * πτ) =
      -Complex.I * q ^ 2 * s'⁻¹ ^ 6 *
        (P (q ^ 16) (q ^ 16) * P (-q ^ 6) (q ^ 16) * P (-q ^ 10) (q ^ 16)) := by
    have h := theta16_at_c_pi_tau hτ 6 (by decide)
    simp only [Nat.cast_ofNat, Nat.reduceSub] at h
    rw [hq'2, hq'6, hq'10, hq'16] at h
    simpa only [θ, πτ, s', mul_neg, neg_mul] using h
  have hθ2t : θ (2 * πτ) =
      -Complex.I * q ^ 2 * s'⁻¹ ^ 2 *
        (P (q ^ 16) (q ^ 16) * P (-q ^ 2) (q ^ 16) * P (-q ^ 14) (q ^ 16)) := by
    have h := theta16_at_c_pi_tau hτ 2 (by decide)
    simp only [Nat.cast_ofNat, Nat.reduceSub] at h
    rw [hq'2, hq'14, hq'16] at h
    simpa only [θ, πτ, s', mul_neg, neg_mul] using h
  -- Nonzero `P` terms.
  have h16_lt : ‖q ^ 16‖ < 1 := norm_pow_lt hq (by decide)
  have h32_lt : ‖q ^ 32‖ < 1 := norm_pow_lt hq (by decide)
  have h16_ne : P (q ^ 16) (q ^ 16) ≠ 0 := poch_ne_zero h16_lt h16_lt
  have h32_ne : P (q ^ 32) (q ^ 32) ≠ 0 := poch_ne_zero h32_lt h32_lt
  have hp2_ne : P (q ^ 2) (q ^ 32) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by decide)) h32_lt
  have hp6_ne : P (q ^ 6) (q ^ 32) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by decide)) h32_lt
  have hp10_ne : P (q ^ 10) (q ^ 32) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by decide)) h32_lt
  have hp14_ne : P (q ^ 14) (q ^ 32) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by decide)) h32_lt
  have hp18_ne : P (q ^ 18) (q ^ 32) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by decide)) h32_lt
  have hp22_ne : P (q ^ 22) (q ^ 32) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by decide)) h32_lt
  have hp26_ne : P (q ^ 26) (q ^ 32) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by decide)) h32_lt
  have hp30_ne : P (q ^ 30) (q ^ 32) ≠ 0 := poch_ne_zero (norm_pow_lt hq (by decide)) h32_lt
  -- Helper for `q'^(c*(2k+1)) * (-1)^k = I^c * q^(c*(2k+1))` when `c` is odd.
  have hq'_odd : ∀ (c k : ℕ), Odd c →
      q' ^ (c * (2 * k + 1)) * (-1 : ℂ) ^ k = Complex.I ^ c * q ^ (c * (2 * k + 1)) := by
    intro c k ⟨m, hm⟩
    rw [hq'_eq, mul_pow, pow_mul, mul_assoc, mul_comm (q ^ (c * (2 * k + 1))), ← mul_assoc]
    congr 1
    rw [pow_succ, ← pow_mul, show c * (2 * k) = 2 * (c * k) by ring, pow_mul, Complex.I_sq, hm,
      show (2 * m + 1) * k = 2 * (m * k) + k by ring, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul, mul_right_comm, ← pow_add, show k + k = 2 * k by ring, pow_mul, neg_one_sq,
      one_pow, one_mul]
  have hq'_16 : ∀ k : ℕ, q' ^ (16 * (2 * k + 1)) = q ^ (16 * (2 * k + 1)) := fun k => by
    rw [pow_mul, hq'16, ← pow_mul]
  have hq'_def : Complex.exp (2 * Real.pi * Complex.I * τ) = q' := rfl
  -- Now prove both conjuncts!
  constructor
  · -- Conjunct 1: `(3, 5)` -> `E * (I₁ + 1 / I₁)` from `hm.2`.
    have h2 := hm.2
    rw [hq'_def] at h2
    -- Simplify LHS of `hm.2` to `-I * (S(3,5) - S(11,13))`.
    have hlhs2 : (∑' n : ℕ,
        (q' ^ (3 * (n + 1)) - q' ^ (5 * (n + 1)) - q' ^ (11 * (n + 1)) + q' ^ (13 * (n + 1))) /
          (1 - q' ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * (Real.pi / 4))) =
        -Complex.I *
          (∑' k : ℕ, (q ^ (3 * (2 * k + 1)) + q ^ (5 * (2 * k + 1))) /
              (1 - q ^ (16 * (2 * k + 1))) -
           ∑' k : ℕ, (q ^ (11 * (2 * k + 1)) + q ^ (13 * (2 * k + 1))) /
             (1 - q ^ (16 * (2 * k + 1)))) := by
      rw [tsum_even_only_of_odd_zero _ (fun k => by
        rw [sin_nat_succ_mul_pi_div_two, ite_eq_right_iff.mpr (by rintro ⟨m, hm⟩; omega),
          mul_zero])]
      have hs35 : Summable (fun k : ℕ =>
          (q ^ (3 * (2 * k + 1)) + q ^ (5 * (2 * k + 1))) / (1 - q ^ (16 * (2 * k + 1)))) := by
        simpa only [add_div] using
          (summable_odd_lambert hq 3 (by decide)).add (summable_odd_lambert hq 5 (by decide))
      have hs1113 : Summable (fun k : ℕ =>
          (q ^ (11 * (2 * k + 1)) + q ^ (13 * (2 * k + 1))) / (1 - q ^ (16 * (2 * k + 1)))) := by
        simpa only [add_div] using
          (summable_odd_lambert hq 11 (by decide)).add (summable_odd_lambert hq 13 (by decide))
      rw [← hs35.tsum_sub hs1113, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [sin_nat_succ_mul_pi_div_two,
        ite_eq_left_iff.mpr (fun h => absurd ⟨k, by omega⟩ h), Nat.mul_div_right k two_pos,
        hq'_16 k]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      have hI5 : Complex.I ^ 5 = Complex.I := by
        rw [show (5 : ℕ) = 2 * 2 + 1 by decide, pow_succ, pow_mul, Complex.I_sq]; norm_num
      have hI11 : Complex.I ^ 11 = -Complex.I := by
        rw [show (11 : ℕ) = 2 * 5 + 1 by decide, pow_succ, pow_mul, Complex.I_sq]; norm_num
      have hI13 : Complex.I ^ 13 = Complex.I := by
        rw [show (13 : ℕ) = 2 * 6 + 1 by decide, pow_succ, pow_mul, Complex.I_sq]; norm_num
      have h3 := hq'_odd 3 k (by decide)
      have h5 := hq'_odd 5 k (by decide)
      have h11 := hq'_odd 11 k (by decide)
      have h13 := hq'_odd 13 k (by decide)
      rw [hI3] at h3; rw [hI5] at h5; rw [hI11] at h11; rw [hI13] at h13
      rw [div_mul_eq_mul_div, add_mul, sub_mul, sub_mul, h3, h5, h11, h13]
      ring
    -- Evaluate denominator of `hm.2`.
    have hp3 := theta16_pi_div_four_pair hτ 3 (by decide) (by decide)
    have hp5 := theta16_pi_div_four_pair hτ 5 (by decide) (by decide)
    simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.reduceMul] at hp3 hp5
    rw [hq'_def] at hp3 hp5
    rw [hq'16, hq'32, hq'6, hq'26, neg_neg, neg_neg] at hp3
    rw [hq'16, hq'32, hq'10, hq'22, neg_neg, neg_neg] at hp5
    have hden : 4 * θ (Real.pi / 4 + 3 * πτ) * θ (Real.pi / 4 - 3 * πτ) *
        θ (Real.pi / 4 + 5 * πτ) * θ (Real.pi / 4 - 5 * πτ) =
        4 * P (q ^ 16) (q ^ 16) ^ 4 *
          (P (q ^ 6) (q ^ 32) * P (q ^ 26) (q ^ 32) *
            P (q ^ 10) (q ^ 32) * P (q ^ 22) (q ^ 32)) := by
      have hre : 4 * θ (Real.pi / 4 + 3 * πτ) * θ (Real.pi / 4 - 3 * πτ) *
          θ (Real.pi / 4 + 5 * πτ) * θ (Real.pi / 4 - 5 * πτ) =
          4 * (θ (Real.pi / 4 + 3 * πτ) * θ (Real.pi / 4 - 3 * πτ)) *
            (θ (Real.pi / 4 + 5 * πτ) * θ (Real.pi / 4 - 5 * πτ)) := by ring
      rw [hre, hp3, hp5]
      have hq35 : q' ^ 4 * (q' ^ 3)⁻¹ * (q' ^ 4 * (q' ^ 5)⁻¹) = 1 := by
        have h35 : q' ^ 3 * q' ^ 5 = q' ^ 8 := by rw [← pow_add]
        calc
          q' ^ 4 * (q' ^ 3)⁻¹ * (q' ^ 4 * (q' ^ 5)⁻¹)
            = (q' ^ 4 * q' ^ 4) * ((q' ^ 3)⁻¹ * (q' ^ 5)⁻¹) := by ring
          _ = q' ^ 8 * (q' ^ 8)⁻¹ := by rw [← pow_add, ← mul_inv, h35]
          _ = 1 := mul_inv_cancel₀ (pow_ne_zero 8 hq'0)
      calc
        4 * (q' ^ 4 * (q' ^ 3)⁻¹ * P (q ^ 16) (q ^ 16) ^ 2 *
              P (q ^ 6) (q ^ 32) * P (q ^ 26) (q ^ 32)) *
            (q' ^ 4 * (q' ^ 5)⁻¹ * P (q ^ 16) (q ^ 16) ^ 2 *
              P (q ^ 10) (q ^ 32) * P (q ^ 22) (q ^ 32))
          = 4 * (q' ^ 4 * (q' ^ 3)⁻¹ * (q' ^ 4 * (q' ^ 5)⁻¹)) * P (q ^ 16) (q ^ 16) ^ 4 *
              (P (q ^ 6) (q ^ 32) * P (q ^ 26) (q ^ 32) *
                P (q ^ 10) (q ^ 32) * P (q ^ 22) (q ^ 32)) := by ring
        _ = _ := by rw [hq35]; ring
    have hentry := poch_sum_sq_entry30 hq hq0 1 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at hentry
    apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
    dsimp only [θ] at hd0 hθ8 hθ2 hθ2t hden
    rw [← hlhs2, h2, hden, hd0, hθ2t, hθ8, hθ2, hs'inv2]
    dsimp only [E, I₁]
    rw [inv_pow]
    field_simp [hq0, h16_ne, h32_ne, hp6_ne, hp10_ne, hp22_ne, hp26_ne]
    rw [Complex.I_sq]
    linear_combination -4 * hentry
  · -- Conjunct 2: `(1, 7)` -> `E * (I₂ + 1 / I₂)` from `hm.1`.
    have h1 := hm.1
    rw [hq'_def] at h1
    have hlhs1 : (∑' n : ℕ,
        (q' ^ (n + 1) - q' ^ (7 * (n + 1)) - q' ^ (9 * (n + 1)) + q' ^ (15 * (n + 1))) /
          (1 - q' ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * (Real.pi / 4))) =
        Complex.I *
          (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (7 * (2 * k + 1))) / (1 - q ^ (16 * (2 * k + 1))) -
           ∑' k : ℕ, (q ^ (9 * (2 * k + 1)) + q ^ (15 * (2 * k + 1))) /
             (1 - q ^ (16 * (2 * k + 1)))) := by
      rw [tsum_even_only_of_odd_zero _ (fun k => by
        rw [sin_nat_succ_mul_pi_div_two, ite_eq_right_iff.mpr (by rintro ⟨m, hm⟩; omega),
          mul_zero])]
      have hs17 : Summable (fun k : ℕ =>
          (q ^ (2 * k + 1) + q ^ (7 * (2 * k + 1))) / (1 - q ^ (16 * (2 * k + 1)))) := by
        simpa only [add_div, one_mul] using
          (summable_odd_lambert hq 1 (by decide)).add (summable_odd_lambert hq 7 (by decide))
      have hs915 : Summable (fun k : ℕ =>
          (q ^ (9 * (2 * k + 1)) + q ^ (15 * (2 * k + 1))) / (1 - q ^ (16 * (2 * k + 1)))) := by
        simpa only [add_div] using
          (summable_odd_lambert hq 9 (by decide)).add (summable_odd_lambert hq 15 (by decide))
      rw [← hs17.tsum_sub hs915, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [sin_nat_succ_mul_pi_div_two,
        ite_eq_left_iff.mpr (fun h => absurd ⟨k, by omega⟩ h), Nat.mul_div_right k two_pos,
        hq'_16 k]
      have hI7 : Complex.I ^ 7 = -Complex.I := by
        rw [show (7 : ℕ) = 2 * 3 + 1 by decide, pow_succ, pow_mul, Complex.I_sq]; norm_num
      have hI9 : Complex.I ^ 9 = Complex.I := by
        rw [show (9 : ℕ) = 2 * 4 + 1 by decide, pow_succ, pow_mul, Complex.I_sq]; norm_num
      have hI15 : Complex.I ^ 15 = -Complex.I := by
        rw [show (15 : ℕ) = 2 * 7 + 1 by decide, pow_succ, pow_mul, Complex.I_sq]; norm_num
      have h1' := hq'_odd 1 k (by decide)
      have h7 := hq'_odd 7 k (by decide)
      have h9 := hq'_odd 9 k (by decide)
      have h15 := hq'_odd 15 k (by decide)
      simp only [one_mul, pow_one] at h1'
      rw [hI7] at h7; rw [hI9] at h9; rw [hI15] at h15
      rw [div_mul_eq_mul_div, add_mul, sub_mul, sub_mul, h1', h7, h9, h15]
      ring
    have hp1 := theta16_pi_div_four_pair hτ 1 (by decide) (by decide)
    have hp7 := theta16_pi_div_four_pair hτ 7 (by decide) (by decide)
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, pow_one, Nat.reduceSub, Nat.reduceMul]
      at hp1 hp7
    rw [hq'_def] at hp1 hp7
    rw [hq'16, hq'32, hq'2, hq'30, neg_neg, neg_neg] at hp1
    rw [hq'16, hq'32, hq'14, hq'18, neg_neg, neg_neg] at hp7
    have hden : 4 * θ (Real.pi / 4 + πτ) * θ (Real.pi / 4 - πτ) *
        θ (Real.pi / 4 + 7 * πτ) * θ (Real.pi / 4 - 7 * πτ) =
        4 * P (q ^ 16) (q ^ 16) ^ 4 *
          (P (q ^ 2) (q ^ 32) * P (q ^ 30) (q ^ 32) *
            P (q ^ 14) (q ^ 32) * P (q ^ 18) (q ^ 32)) := by
      have hre : 4 * θ (Real.pi / 4 + πτ) * θ (Real.pi / 4 - πτ) *
          θ (Real.pi / 4 + 7 * πτ) * θ (Real.pi / 4 - 7 * πτ) =
          4 * (θ (Real.pi / 4 + πτ) * θ (Real.pi / 4 - πτ)) *
            (θ (Real.pi / 4 + 7 * πτ) * θ (Real.pi / 4 - 7 * πτ)) := by ring
      rw [hre, hp1, hp7]
      have hq17 : q' ^ 4 * q'⁻¹ * (q' ^ 4 * (q' ^ 7)⁻¹) = 1 := by
        have h17 : q' * q' ^ 7 = q' ^ 8 := by rw [← pow_succ']
        calc
          q' ^ 4 * q'⁻¹ * (q' ^ 4 * (q' ^ 7)⁻¹)
            = (q' ^ 4 * q' ^ 4) * (q'⁻¹ * (q' ^ 7)⁻¹) := by ring
          _ = q' ^ 8 * (q' ^ 8)⁻¹ := by rw [← pow_add, ← mul_inv, h17]
          _ = 1 := mul_inv_cancel₀ (pow_ne_zero 8 hq'0)
      calc
        4 * (q' ^ 4 * q'⁻¹ * P (q ^ 16) (q ^ 16) ^ 2 *
              P (q ^ 2) (q ^ 32) * P (q ^ 30) (q ^ 32)) *
            (q' ^ 4 * (q' ^ 7)⁻¹ * P (q ^ 16) (q ^ 16) ^ 2 *
              P (q ^ 14) (q ^ 32) * P (q ^ 18) (q ^ 32))
          = 4 * (q' ^ 4 * q'⁻¹ * (q' ^ 4 * (q' ^ 7)⁻¹)) * P (q ^ 16) (q ^ 16) ^ 4 *
              (P (q ^ 2) (q ^ 32) * P (q ^ 30) (q ^ 32) *
                P (q ^ 14) (q ^ 32) * P (q ^ 18) (q ^ 32)) := by ring
        _ = _ := by rw [hq17]; ring
    have hentry := poch_sum_sq_entry30 hq hq0 3 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at hentry
    apply mul_left_cancel₀ Complex.I_ne_zero
    dsimp only [θ] at hd0 hθ8 hθ2 hθ6' hden
    rw [← hlhs1, h1, hden, hd0, hθ8, hθ6', hθ2, hs'inv6]
    dsimp only [E, I₂]
    rw [inv_pow, inv_pow]
    field_simp [hq0, h16_ne, h32_ne, hp2_ne, hp14_ne, hp18_ne, hp30_ne]
    rw [Complex.I_sq]
    linear_combination 4 * hentry

end ramanujanOrderSixteen_corollaries

/-- **Odd Lambert series for Ramanujan's continued fractions of order sixteen.** Write
$(a; q)_\infty = \prod_{n \ge 0} (1 - a q^n)$ and $(a, b; q)_\infty = (a; q)_\infty (b; q)_\infty$.
For a complex number $q$ with $|q| < 1$, put
$S(a, b) = \sum_{k \ge 0} (q^{a(2k+1)} + q^{b(2k+1)}) / (1 - q^{16(2k+1)})$, a sum over the odd
multiples $n = 2k + 1$, and
$E = q^4 (q^{32}; q^{32})_\infty^4 / (q^{16}; q^{16})_\infty^2$,
$I_1 = q (q^6, q^{26}; q^{32})_\infty / (q^{10}, q^{22}; q^{32})_\infty$ and
$I_2 = q^3 (q^2, q^{30}; q^{32})_\infty / (q^{14}, q^{18}; q^{32})_\infty$. Then
$S(3, 5) - S(11, 13) = E (I_1 + 1/I_1)$ and $S(1, 7) - S(9, 15) = E (I_2 + 1/I_2)$.
At $q = 0$, where $I_1 = I_2 = 0$, the quotients $1/I_1$ and $1/I_2$ are read as $0$ and both
sides of each identity are $0$.

Here $I_1$ and $I_2$ are $I_1(q^2)$ and $I_2(q^2)$ for Ramanujan's continued fractions of order
sixteen $I_1(q) = q^{1/2} (q^3, q^{13}; q^{16})_\infty / (q^5, q^{11}; q^{16})_\infty$ and
$I_2(q) = q^{3/2} (q, q^{15}; q^{16})_\infty / (q^7, q^9; q^{16})_\infty$, and $E$ is the eta
quotient $\eta^4(32\tau) / \eta^2(16\tau)$ for $q = e^{2 \pi i \tau}$, where
$\eta(\tau) = q^{1/24} (q; q)_\infty$.

Source: A. Vanitha, Nasser Abdo Saeed Bulkhali, and M. P. Chaudhary, *On a Ramanujan’s
Continued Fraction of Order Sixteen and New Eisenstein Series Identities*, INTEGERS 25 (2025),
Article A16, Theorem 2, Equations (54)-(55) (`integers-2025-A16-thm-2`). -/
public theorem lambert_odd_order_sixteen_eq_continuedFraction (q : ℂ) (hq : ‖q‖ < 1) :
    let E : ℂ := q ^ 4 * qPochhammerInfRaw (q ^ 32) (q ^ 32) ^ 4 /
      qPochhammerInfRaw (q ^ 16) (q ^ 16) ^ 2
    let I₁ : ℂ := q *
      (qPochhammerInfRaw (q ^ 6) (q ^ 32) * qPochhammerInfRaw (q ^ 26) (q ^ 32)) /
      (qPochhammerInfRaw (q ^ 10) (q ^ 32) * qPochhammerInfRaw (q ^ 22) (q ^ 32))
    let I₂ : ℂ := q ^ 3 *
      (qPochhammerInfRaw (q ^ 2) (q ^ 32) * qPochhammerInfRaw (q ^ 30) (q ^ 32)) /
      (qPochhammerInfRaw (q ^ 14) (q ^ 32) * qPochhammerInfRaw (q ^ 18) (q ^ 32))
    (∑' k : ℕ, (q ^ (3 * (2 * k + 1)) + q ^ (5 * (2 * k + 1))) / (1 - q ^ (16 * (2 * k + 1))) -
        ∑' k : ℕ, (q ^ (11 * (2 * k + 1)) + q ^ (13 * (2 * k + 1))) /
          (1 - q ^ (16 * (2 * k + 1)))) = E * (I₁ + 1 / I₁) ∧
    (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (7 * (2 * k + 1))) / (1 - q ^ (16 * (2 * k + 1))) -
        ∑' k : ℕ, (q ^ (9 * (2 * k + 1)) + q ^ (15 * (2 * k + 1))) /
          (1 - q ^ (16 * (2 * k + 1)))) = E * (I₂ + 1 / I₂) := by
  by_cases hq0 : q = 0
  · subst q
    simp [zero_pow (Nat.succ_ne_zero _)]
  · exact odd_lambert_of_pair hq hq0

end

end MetaMathlibExt
