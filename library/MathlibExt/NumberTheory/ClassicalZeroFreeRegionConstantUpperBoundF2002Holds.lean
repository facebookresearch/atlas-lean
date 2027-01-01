/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundDlVP1899Holds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities
import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds.Internal.DigammaBounds
import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds.Internal.XiPartialFractions
import MathlibExt.NumberTheory.LSeries.RiemannXi
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.PartialFractions

/-!
# The classical zero-free region with constant `8.463`

The Riemann zeta function has no zero `σ + i t` with `|t| ≥ 2` and
`σ > 1 - 1 / (8.463 log |t|)`. Hence the classical zero-free-region constant `C₈` of
Optimization Problem 8a, the infimum of the admissible constants, is at most `8.463`.

Mossinghoff and Trudgian (2015, Table 1) list Ford (2002) with R₀ = 8.463 for the classical
zero-free region σ > 1 − 1/(R₀ log|t|). This formalisation makes no claim of independence or
priority.

## Main result

* `upperBound_F2002_holds`: `classicalZeroFreeRegionConstant ≤ 8.463`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

open Complex RiemannXi ArithmeticFunction Filter Topology
open MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds.Internal

/-- The statement that `C₈ ≤ 8.463`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_F2002 : Prop :=
  classicalZeroFreeRegionConstant ≤ 8.463

/-- `F(s) = -Re (ζ'/ζ (s))`. -/
private noncomputable def negReLogDeriv (s : ℂ) : ℝ := -(logDeriv riemannZeta s).re

/-- The Gamma-factor part `G(s) = Re ψ(s / 2 + 1) / 2 - log π / 2`. -/
private noncomputable def gammaPart (s : ℂ) : ℝ := (digamma (s / 2 + 1)).re / 2 - Real.log Real.pi
    / 2

/-! ### The logarithmic derivative of `ζ` through `ξ` -/

/-- `K(s, u) = Re (1 / (s - u)) + Re (1 / (s - 1 + conj u))`. -/
private noncomputable def pairKernel (s u : ℂ) : ℝ :=
  (1 / (s - u)).re + (1 / (s - 1 + starRingEnd ℂ u)).re

private theorem negReLogDeriv_eq {s : ℂ} (hs : 1 < s.re) :
    negReLogDeriv s = (1 / (s - 1)).re + gammaPart s - (logDeriv riemannXi s).re := by
  rw [MetaMathlibExt.logDeriv_riemannXi_eq hs, negReLogDeriv, gammaPart, logDeriv_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re]
  ring

/-- `F(s) ≤ Re (1 / (s - 1)) + G(s)` for `Re s > 1`. -/
private theorem negReLogDeriv_le {s : ℂ} (hs : 1 < s.re) :
    negReLogDeriv s ≤ (1 / (s - 1)).re + gammaPart s := by
  have h := re_logDeriv_riemannXi_sub_nonneg (κ := 0) hs hs fun u hu => by
    rw [zero_mul]; exact (re_one_div_add_re_one_div_pos hs hu).le
  rw [negReLogDeriv_eq hs]
  linarith

/-- **Stechkin's comparison.** Let `1 < Re s`, `1 < Re s₁` and `κ` be such that
`κ K(s₁, u) ≤ K(s, u)` for every zero `u` of `ξ`. Then
`F(s) - κ F(s₁) ≤ Re (1 / (s - 1)) - κ Re (1 / (s₁ - 1)) + (G(s) - κ G(s₁))`. -/
private theorem negReLogDeriv_sub_le {s s₁ : ℂ} {κ : ℝ} (hs : 1 < s.re) (hs₁ : 1 < s₁.re)
    (hK : ∀ u, riemannXi u = 0 → κ * pairKernel s₁ u ≤ pairKernel s u) :
    negReLogDeriv s - κ * negReLogDeriv s₁ ≤ (1 / (s - 1)).re - κ * (1 / (s₁ - 1)).re +
      (gammaPart s - κ * gammaPart s₁) := by
  have h := re_logDeriv_riemannXi_sub_nonneg hs hs₁ hK
  rw [negReLogDeriv_eq hs, negReLogDeriv_eq hs₁]
  nlinarith

/-- Under the hypotheses of `negReLogDeriv_sub_le`, every zero `ρ` of `ξ` with `Re ρ ≠ 1 / 2`
satisfies `F(s) - κ F(s₁) ≤ Re (1 / (s - 1)) - κ Re (1 / (s₁ - 1)) + (G(s) - κ G(s₁)) - D`,
where `D = K(s, ρ) - κ K(s₁, ρ)`. -/
private theorem negReLogDeriv_sub_le_of_zero {s s₁ ρ : ℂ} {κ : ℝ} (hs : 1 < s.re) (hs₁ : 1 < s₁.re)
    (hK : ∀ u, riemannXi u = 0 → κ * pairKernel s₁ u ≤ pairKernel s u)
    (hρ : riemannXi ρ = 0) (hρre : ρ.re ≠ 1 / 2) :
    negReLogDeriv s - κ * negReLogDeriv s₁ ≤ (1 / (s - 1)).re - κ * (1 / (s₁ - 1)).re +
      (gammaPart s - κ * gammaPart s₁) - (pairKernel s ρ - κ * pairKernel s₁ ρ) := by
  have h := kernel_sub_le_re_logDeriv_riemannXi_sub hs hs₁ hK hρ hρre
  rw [negReLogDeriv_eq hs, negReLogDeriv_eq hs₁]
  unfold pairKernel
  nlinarith

/-! ### The Dirichlet series of `-ζ'/ζ` -/

/-- For `Re s > 1`, `F(s) = ∑ Λ(n) n^{-Re s} cos (Im s log n)`. -/
private theorem hasSum_negReLogDeriv {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-s.re) *
      Real.cos (s.im * Real.log n)) (negReLogDeriv s) := by
  have hL := (LSeriesSummable_vonMangoldt hs).hasSum
  have hre := hL.mapL Complex.reCLM
  have hval : (∑' n, LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n).re =
      negReLogDeriv s := by
    change (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s).re = _
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, negReLogDeriv, logDeriv_apply, neg_div,
      Complex.neg_re]
  simp only [Complex.reCLM_apply] at hre
  rw [hval] at hre
  refine hre.congr_fun fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn.ne']
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hcpow : (n : ℂ) ^ s = Complex.exp (Real.log n * s) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hn0.le]
    rw [hcpow, div_eq_mul_inv, ← Complex.exp_neg, Complex.re_ofReal_mul, Complex.exp_re]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.neg_im, Complex.mul_im, add_zero]
    rw [Real.rpow_def_of_pos hn0, Real.cos_neg]
    ring_nf

private theorem hasSum_negReLogDeriv_ofReal {σ : ℝ} (hσ : 1 < σ) (τ : ℝ) :
    HasSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) *
      Real.cos (τ * Real.log n)) (negReLogDeriv (σ + τ * I)) := by
  have h := hasSum_negReLogDeriv (s := (σ : ℂ) + τ * I) (by simpa using hσ)
  simpa using h

/-- `F(s) ≤ F(Re s)` for `Re s > 1`. -/
private theorem negReLogDeriv_le_re {s : ℂ} (hs : 1 < s.re) :
    negReLogDeriv s ≤ negReLogDeriv (s.re : ℂ) := by
  have h1 := hasSum_negReLogDeriv hs
  have h2 := hasSum_negReLogDeriv (s := (s.re : ℂ)) (by simpa using hs)
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, Real.cos_zero, mul_one] at h2
  refine hasSum_le (fun n => ?_) h1 h2
  have h0 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-s.re) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log n)
      ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-s.re) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) h0
    _ = _ := mul_one _

/-! ### Nonnegative combinations -/

/-- For `N : ℕ` and real `φ`, `0 ≤ ∑_{m, m' ≤ N} cos ((m - m') φ)`. -/
private theorem sum_cos_sub_nonneg (N : ℕ) (φ : ℝ) :
    0 ≤ ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
      Real.cos (((m : ℝ) - m') * φ) := by
  have h : ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
      Real.cos (((m : ℝ) - m') * φ) =
      (∑ m ∈ Finset.range (N + 1), Real.cos (m * φ)) ^ 2 +
        (∑ m ∈ Finset.range (N + 1), Real.sin (m * φ)) ^ 2 := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [sub_mul, Real.cos_sub]
  rw [h]
  positivity

private theorem sum_sin_sub_eq_zero (N : ℕ) (φ : ℝ) :
    ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
      Real.sin (((m : ℝ) - m') * φ) = 0 := by
  have h : ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
      Real.sin (((m : ℝ) - m') * φ) = ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
      Real.sin (((m' : ℝ) - m) * φ) := Finset.sum_comm
  have h2 : ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
      Real.sin (((m' : ℝ) - m) * φ) = -∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
      Real.sin (((m : ℝ) - m') * φ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [← Real.sin_neg]; ring_nf
  linarith

/-- If `∑_{k < 5} a_k cos (k θ) ≥ 0` for every real `θ` and `c ≥ 0`, then
`0 ≤ ∑_{k < 5} ∑_{m, m' ≤ N} a_k c cos ((k t + (m - m') η) ℓ)` for all real `ℓ`, `t` and `η`. -/
private theorem sum_cos_comb_nonneg (a : ℕ → ℝ)
    (hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ Finset.range 5, a k * Real.cos (k * θ)) (N : ℕ) {c : ℝ}
    (hc0 : 0 ≤ c) (ℓ t η : ℝ) :
    0 ≤ ∑ k ∈ Finset.range 5, ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
      a k * (c * Real.cos (((k : ℝ) * t + ((m : ℝ) - m') * η) * ℓ)) := by
  have hterm : ∀ k : ℕ, ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
      a k * (c * Real.cos (((k : ℝ) * t + ((m : ℝ) - m') * η) * ℓ)) =
      c * (a k * Real.cos (k * (t * ℓ))) * ∑ m ∈ Finset.range (N + 1),
        ∑ m' ∈ Finset.range (N + 1), Real.cos (((m : ℝ) - m') * (η * ℓ)) -
      c * (a k * Real.sin (k * (t * ℓ))) * ∑ m ∈ Finset.range (N + 1),
        ∑ m' ∈ Finset.range (N + 1), Real.sin (((m : ℝ) - m') * (η * ℓ)) := by
    intro k
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [show ((k : ℝ) * t + ((m : ℝ) - m') * η) * ℓ = k * (t * ℓ) + ((m : ℝ) - m') * (η * ℓ) by
      ring, Real.cos_add]
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, sum_sin_sub_eq_zero, Finset.sum_sub_distrib]
  simp only [mul_zero, Finset.sum_const_zero, sub_zero]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_nonneg (mul_nonneg hc0 (hP _)) (sum_cos_sub_nonneg N _)

/-- **Positivity.** For `σ > 1`, real `t` and `η`, real `a₀, …, a₄` with
`∑_{k < 5} a_k cos (k θ) ≥ 0` for every real `θ`, and `N : ℕ`,
`0 ≤ ∑_{k < 5} ∑_{m, m' ≤ N} a_k F(σ + i (k t + (m - m') η))`. -/
private theorem sum_negReLogDeriv_nonneg {σ t η : ℝ} (hσ : 1 < σ) (a : ℕ → ℝ)
    (hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ Finset.range 5, a k * Real.cos (k * θ)) (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.range 5, ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
      a k * negReLogDeriv (σ + (((k : ℝ) * t + ((m : ℝ) - m') * η : ℝ) : ℂ) * I) := by
  have hsum := hasSum_sum (s := Finset.range 5) fun k _ =>
    hasSum_sum (s := Finset.range (N + 1)) fun m _ =>
      hasSum_sum (s := Finset.range (N + 1)) fun m' _ =>
        (hasSum_negReLogDeriv_ofReal hσ ((k : ℝ) * t + ((m : ℝ) - m') * η)).mul_left (a k)
  refine hsum.nonneg fun n => ?_
  exact sum_cos_comb_nonneg a hP N
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (Real.log n) t η

/-! ### Stechkin's kernel inequality -/

/-- `K(σ, β, y) = (σ - β) / ((σ - β) ^ 2 + y ^ 2) + (σ - 1 + β) / ((σ - 1 + β) ^ 2 + y ^ 2)`. -/
private noncomputable def kernel (σ β y : ℝ) : ℝ :=
  (σ - β) / ((σ - β) ^ 2 + y ^ 2) + (σ - 1 + β) / ((σ - 1 + β) ^ 2 + y ^ 2)

private theorem pairKernel_eq (σ τ : ℝ) (u : ℂ) :
    pairKernel (σ + τ * I) u = kernel σ u.re (τ - u.im) := by
  simp only [pairKernel, kernel, one_div, Complex.inv_re, Complex.normSq_apply, Complex.sub_re,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im]
  ring_nf

/-- The polynomial form of Stechkin's inequality: for `1 ≤ S ≤ 11 / 10`, `0 ≤ p ≤ 121 / 400`,
`1137 / 1000 ≤ q ≤ 3 / 2` and `Y ≥ 0`,
`(2 / 5) (12 / 5) (q + Y) (p ^ 2 + Y (S ^ 2 - 2 p) + Y ^ 2) ≤
S (p + Y) (q ^ 2 + Y ((12 / 5) ^ 2 - 2 q) + Y ^ 2)`. -/
private theorem stechkin_poly {S p q Y : ℝ} (hS1 : 1 ≤ S) (hS2 : S ≤ 11 / 10) (hp0 : 0 ≤ p)
    (hpmax : p ≤ 121 / 400) (hq1 : 1137 / 1000 ≤ q) (hq2 : q ≤ 3 / 2) (hY0 : 0 ≤ Y) :
    2 / 5 * (12 / 5) * (q + Y) * (p ^ 2 + Y * (S ^ 2 - 2 * p) + Y ^ 2) ≤
      S * (p + Y) * (q ^ 2 + Y * ((12 / 5) ^ 2 - 2 * q) + Y ^ 2) := by
  have hS0 : 0 ≤ S := by linarith
  have hq0 : 0 ≤ q := by linarith
  have c3 : 0 ≤ S - 2 / 5 * (12 / 5) := by linarith
  have c2 : 0 ≤ S * ((12 / 5) ^ 2 - 2 * q + p) - 2 / 5 * (12 / 5) * (S ^ 2 - 2 * p + q) := by
    have h1 : 0 ≤ S * (144 / 25 - 2 * q - 24 / 25 * S - 213 / 125) :=
      mul_nonneg hS0 (by linarith)
    have h2 : 0 ≤ p * (S + 48 / 25) := mul_nonneg hp0 (by linarith)
    have e : S * ((12 / 5) ^ 2 - 2 * q + p) - 2 / 5 * (12 / 5) * (S ^ 2 - 2 * p + q) =
        S * (144 / 25 - 2 * q - 24 / 25 * S - 213 / 125) + 213 / 125 * S + p * (S + 48 / 25) -
          24 / 25 * q := by ring
    linarith
  have c1 : 0 ≤ S * (q ^ 2 + (12 / 5) ^ 2 * p - 2 * p * q) -
      2 / 5 * (12 / 5) * (p ^ 2 + q * S ^ 2 - 2 * p * q) := by
    have h1 : 0 ≤ S * q * (q - 24 / 25 * S) := mul_nonneg (mul_nonneg hS0 hq0) (by linarith)
    have h3 : 0 ≤ S * (144 / 25 - 2 * q) := mul_nonneg hS0 (by linarith)
    have h4 : 0 ≤ 144 / 25 * S - 2 * S * q + 48 / 25 * q - 24 / 25 * p := by
      have e : 144 / 25 * S - 2 * S * q = S * (144 / 25 - 2 * q) := by ring
      linarith
    have h2 : 0 ≤ p * (144 / 25 * S - 2 * S * q + 48 / 25 * q - 24 / 25 * p) :=
      mul_nonneg hp0 h4
    have e : S * (q ^ 2 + (12 / 5) ^ 2 * p - 2 * p * q) -
        2 / 5 * (12 / 5) * (p ^ 2 + q * S ^ 2 - 2 * p * q) =
        S * q * (q - 24 / 25 * S) +
          p * (144 / 25 * S - 2 * S * q + 48 / 25 * q - 24 / 25 * p) := by ring
    linarith
  have c0 : 0 ≤ p * q * (S * q - 2 / 5 * (12 / 5) * p) := by
    have h1 : 0 ≤ (S - 1) * q := mul_nonneg (by linarith) hq0
    have e : S * q = (S - 1) * q + q := by ring
    have : 0 ≤ S * q - 2 / 5 * (12 / 5) * p := by linarith
    exact mul_nonneg (mul_nonneg hp0 hq0) this
  have key : S * (p + Y) * (q ^ 2 + Y * ((12 / 5) ^ 2 - 2 * q) + Y ^ 2) -
      2 / 5 * (12 / 5) * (q + Y) * (p ^ 2 + Y * (S ^ 2 - 2 * p) + Y ^ 2) =
      (S - 2 / 5 * (12 / 5)) * Y ^ 3 +
      (S * ((12 / 5) ^ 2 - 2 * q + p) - 2 / 5 * (12 / 5) * (S ^ 2 - 2 * p + q)) * Y ^ 2 +
      (S * (q ^ 2 + (12 / 5) ^ 2 * p - 2 * p * q) -
        2 / 5 * (12 / 5) * (p ^ 2 + q * S ^ 2 - 2 * p * q)) * Y +
      p * q * (S * q - 2 / 5 * (12 / 5) * p) := by ring
  have h3 := mul_nonneg c3 (pow_nonneg hY0 3)
  have h2 := mul_nonneg c2 (pow_nonneg hY0 2)
  have h1 := mul_nonneg c1 hY0
  linarith

/-- **Stechkin's inequality** for `σ₁ = 17 / 10` and `κ = 2 / 5`: for `1 < σ ≤ 21 / 20`,
`0 ≤ β ≤ 1` and real `y`, `(2 / 5) K(17 / 10, β, y) ≤ K(σ, β, y)`. -/
private theorem kernel_stechkin {σ β y : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 21 / 20) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : 2 / 5 * kernel (17 / 10) β y ≤ kernel σ β y := by
  have hA0 : 0 < σ - β := by linarith
  have hB0 : 0 < σ - 1 + β := by linarith
  have hA₁0 : 0 < 17 / 10 - β := by linarith
  have hB₁0 : 0 < 17 / 10 - 1 + β := by linarith
  have hY0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hd1 : 0 < (σ - β) ^ 2 + y ^ 2 := by positivity
  have hd2 : 0 < (σ - 1 + β) ^ 2 + y ^ 2 := by positivity
  have hd3 : 0 < (17 / 10 - β) ^ 2 + y ^ 2 := by positivity
  have hd4 : 0 < (17 / 10 - 1 + β) ^ 2 + y ^ 2 := by positivity
  -- the polynomial inequality
  have hp0 : 0 ≤ (σ - β) * (σ - 1 + β) := (mul_pos hA0 hB0).le
  have hpS : 4 * ((σ - β) * (σ - 1 + β)) ≤ (2 * σ - 1) ^ 2 := by
    have e : (2 * σ - 1) ^ 2 - 4 * ((σ - β) * (σ - 1 + β)) = (2 * β - 1) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * β - 1)]
  have hSS : (2 * σ - 1) ^ 2 ≤ 121 / 100 := by
    have e : 121 / 100 - (2 * σ - 1) ^ 2 = (21 / 10 - 2 * σ) * (2 * σ + 1 / 10) := by ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 21 / 10 - 2 * σ)
      (by linarith : (0 : ℝ) ≤ 2 * σ + 1 / 10)]
  have hqp : (17 / 10 - β) * (17 / 10 - 1 + β) =
      (σ - β) * (σ - 1 + β) + (17 / 10 - σ) * (7 / 10 + σ) := by ring
  have hd : 1137 / 1000 ≤ (17 / 10 - σ) * (7 / 10 + σ) := by
    have e : (17 / 10 - σ) * (7 / 10 + σ) - 1137 / 1000 = (σ - 1) * (21 / 20 - σ) +
        21 / 20 * (21 / 20 - σ) + 1 / 2000 := by ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ σ - 1) (by linarith : (0 : ℝ) ≤ 21 / 20 - σ)]
  have hd' : (17 / 10 - σ) * (7 / 10 + σ) ≤ 119 / 100 := by
    have e : 119 / 100 - (17 / 10 - σ) * (7 / 10 + σ) = σ * (σ - 1) := by ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ σ) (by linarith : (0 : ℝ) ≤ σ - 1)]
  have hpoly := stechkin_poly (S := 2 * σ - 1) (p := (σ - β) * (σ - 1 + β))
    (q := (17 / 10 - β) * (17 / 10 - 1 + β)) (Y := y ^ 2) (by linarith) (by linarith) hp0
    (by linarith) (by rw [hqp]; linarith) (by rw [hqp]; linarith) hY0
  have hk1 : kernel (17 / 10) β y = ((17 / 10 - β) * ((17 / 10 - 1 + β) ^ 2 + y ^ 2) +
      ((17 / 10 - β) ^ 2 + y ^ 2) * (17 / 10 - 1 + β)) /
      (((17 / 10 - β) ^ 2 + y ^ 2) * ((17 / 10 - 1 + β) ^ 2 + y ^ 2)) := by
    simp only [kernel]; rw [div_add_div _ _ hd3.ne' hd4.ne']
  have hk : kernel σ β y = ((σ - β) * ((σ - 1 + β) ^ 2 + y ^ 2) +
      ((σ - β) ^ 2 + y ^ 2) * (σ - 1 + β)) /
      (((σ - β) ^ 2 + y ^ 2) * ((σ - 1 + β) ^ 2 + y ^ 2)) := by
    simp only [kernel]; rw [div_add_div _ _ hd1.ne' hd2.ne']
  rw [hk1, hk, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have := hpoly
  ring_nf at this ⊢
  linarith

/-! ### Explicit bounds at single points -/

private theorem one_div_sub_one_re (σ τ : ℝ) :
    (1 / ((σ : ℂ) + τ * I - 1)).re = (σ - 1) / ((σ - 1) ^ 2 + τ ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.one_im]
  ring_nf

private theorem negReLogDeriv_le_ofReal {σ : ℝ} (hσ : 1 < σ) (τ : ℝ) :
    negReLogDeriv (σ + τ * I) ≤ (σ - 1) / ((σ - 1) ^ 2 + τ ^ 2) + gammaPart (σ + τ * I) := by
  have h := negReLogDeriv_le (s := (σ : ℂ) + τ * I) (by simpa using hσ)
  rwa [one_div_sub_one_re] at h

private theorem half_add_one_re (σ τ : ℝ) : (((σ : ℂ) + τ * I) / 2 + 1).re = σ / 2 + 1 := by
  simp

private theorem half_add_one_im (σ τ : ℝ) : (((σ : ℂ) + τ * I) / 2 + 1).im = τ / 2 := by
  simp

/-- `G` near the real axis: `G(σ + iτ) ≤ (log x - 1 / (2 x) + τ ^ 2 / 2) / 2 - log π / 2` with
`x = σ / 2 + 1`, for `σ > 1`. -/
private theorem gammaPart_le_near {σ : ℝ} (hσ : 1 < σ) (τ : ℝ) :
    gammaPart (σ + τ * I) ≤ (Real.log (σ / 2 + 1) - 1 / (2 * (σ / 2 + 1)) + τ ^ 2 / 2) / 2 -
      Real.log Real.pi / 2 := by
  have hw : 1 < (((σ : ℂ) + τ * I) / 2 + 1).re := by rw [half_add_one_re]; linarith
  have h1 := re_digamma_le_add_sq hw
  rw [half_add_one_re, half_add_one_im] at h1
  have h2 := re_digamma_le_log_sub (x := σ / 2 + 1) (by linarith)
  rw [gammaPart]
  have : (τ / 2) ^ 2 * 2 = τ ^ 2 / 2 := by ring
  nlinarith

/-- For `1 < σ ≤ σ₁`, `τ ≠ 0` and `κ ≥ 0`, `G(σ + iτ) - κ G(σ₁ + iτ)` is at most
`(1 - κ) / 2 (log ‖(σ + iτ) / 2 + 1‖ - log π) + (1 / 2 + κ) / |τ|`. -/
private theorem gammaPart_sub_le {σ σ₁ τ κ : ℝ} (hσ : 1 < σ) (hσσ₁ : σ ≤ σ₁) (hτ : τ ≠ 0)
    (hκ : 0 ≤ κ) :
    gammaPart (σ + τ * I) - κ * gammaPart (σ₁ + τ * I) ≤
      (1 - κ) / 2 * (Real.log ‖((σ : ℂ) + τ * I) / 2 + 1‖ - Real.log Real.pi) +
        (1 / 2 + κ) / |τ| := by
  set w := ((σ : ℂ) + τ * I) / 2 + 1 with hw
  set w₁ := ((σ₁ : ℂ) + τ * I) / 2 + 1 with hw₁
  have hwre : 1 < w.re := by rw [hw, half_add_one_re]; linarith
  have hw₁re : 1 < w₁.re := by rw [hw₁, half_add_one_re]; linarith
  have hwim : w.im ≠ 0 := by rw [hw, half_add_one_im]; exact div_ne_zero hτ two_ne_zero
  have hw₁im : w₁.im ≠ 0 := by rw [hw₁, half_add_one_im]; exact div_ne_zero hτ two_ne_zero
  have hup := (log_sub_le_re_digamma_and_le hwre hwim).2
  have hlow := (log_sub_le_re_digamma_and_le hw₁re hw₁im).1
  rw [hw, half_add_one_im] at hup
  rw [hw₁, half_add_one_im] at hlow
  have habs : |τ / 2| = |τ| / 2 := by rw [abs_div, abs_two]
  rw [habs] at hup hlow
  have hτ0 : 0 < |τ| := abs_pos.mpr hτ
  have hnorm : ‖w‖ ≤ ‖w₁‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, hw, hw₁, half_add_one_re, half_add_one_re,
      half_add_one_im, half_add_one_im]
    nlinarith
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr fun h => by rw [h] at hwre; simp at hwre; linarith
  have hlog : Real.log ‖w‖ ≤ Real.log ‖w₁‖ := Real.log_le_log hw0 hnorm
  rw [gammaPart, gammaPart]
  have e1 : 1 / (2 * (|τ| / 2)) = 1 / |τ| := by field_simp
  have e2 : 1 / (|τ| / 2) = 2 / |τ| := by field_simp
  rw [e1] at hup
  rw [e2] at hlow
  have h3 : (1 / 2 + κ) / |τ| = 1 / (2 * |τ|) + κ / |τ| := by field_simp
  have h4 : κ * (2 / |τ|) = 2 * (κ / |τ|) := by ring
  rw [h3]
  have hk1 := mul_le_mul_of_nonneg_left hlog hκ
  have hk2 := mul_le_mul_of_nonneg_left hlow hκ
  have h5 : 1 / |τ| = 2 * (1 / (2 * |τ|)) := by field_simp
  nlinarith

/-- For `τ ≠ 0`, `log ‖(σ + iτ) / 2 + 1‖ = log (|τ| / 2) + log (1 + 4 x ^ 2 / τ ^ 2) / 2`
with `x = σ / 2 + 1`. -/
private theorem log_norm_half_add_one {σ τ : ℝ} (hτ : τ ≠ 0) :
    Real.log ‖((σ : ℂ) + τ * I) / 2 + 1‖ = Real.log (|τ| / 2) +
      Real.log (1 + 4 * (σ / 2 + 1) ^ 2 / τ ^ 2) / 2 := by
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hsq : ‖((σ : ℂ) + τ * I) / 2 + 1‖ ^ 2 = (|τ| / 2) ^ 2 * (1 + 4 * (σ / 2 + 1) ^ 2 / τ
      ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, half_add_one_re, half_add_one_im, div_pow, sq_abs]
    field_simp
    ring
  have h1 : Real.log (‖((σ : ℂ) + τ * I) / 2 + 1‖ ^ 2) = 2 * Real.log ‖((σ : ℂ) + τ * I) / 2 + 1‖ :=
    by rw [Real.log_pow]; push_cast; ring
  have h2 : Real.log ((|τ| / 2) ^ 2 * (1 + 4 * (σ / 2 + 1) ^ 2 / τ ^ 2)) =
      2 * Real.log (|τ| / 2) + Real.log (1 + 4 * (σ / 2 + 1) ^ 2 / τ ^ 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  rw [hsq] at h1
  linarith

/-- `x / (x ^ 2 + y ^ 2) ≤ 1 / x` for `x > 0`. -/
private theorem div_sq_add_le_inv {x y : ℝ} (hx : 0 < x) : x / (x ^ 2 + y ^ 2) ≤ 1 / x := by
  rw [div_le_div_iff₀ (by positivity) hx]
  nlinarith [sq_nonneg y]

/-- **The unimodal bound.** For `0 < u ≤ x ≤ v` and `a ≥ 0`,
`min (u / (u ^ 2 + a)) (v / (v ^ 2 + a)) ≤ x / (x ^ 2 + a)`. -/
private theorem min_le_div_sq_add {u v x a : ℝ} (hu : 0 < u) (hux : u ≤ x) (hxv : x ≤ v) (ha : 0 ≤
    a) :
    min (u / (u ^ 2 + a)) (v / (v ^ 2 + a)) ≤ x / (x ^ 2 + a) := by
  set m := min (u / (u ^ 2 + a)) (v / (v ^ 2 + a)) with hm
  have hm0 : 0 ≤ m := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
  have hmu : m * (u ^ 2 + a) ≤ u := by
    have := min_le_left (u / (u ^ 2 + a)) (v / (v ^ 2 + a))
    rw [← hm, le_div_iff₀ (by positivity)] at this; exact this
  have hmv : m * (v ^ 2 + a) ≤ v := by
    have := min_le_right (u / (u ^ 2 + a)) (v / (v ^ 2 + a))
    rw [← hm, le_div_iff₀ (by nlinarith)] at this; exact this
  rw [le_div_iff₀ (by nlinarith)]
  rcases hux.eq_or_lt with rfl | hux'
  · exact hmu
  have hvu : 0 < v - u := by linarith
  have key : (v - u) * (m * (x ^ 2 + a) - x) = (v - x) * (m * (u ^ 2 + a) - u) +
      (x - u) * (m * (v ^ 2 + a) - v) - m * (v - u) * (x - u) * (v - x) := by ring
  have h1 : (v - x) * (m * (u ^ 2 + a) - u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h2 : (x - u) * (m * (v ^ 2 + a) - v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h3 : 0 ≤ m * (v - u) * (x - u) * (v - x) :=
    mul_nonneg (mul_nonneg (mul_nonneg hm0 hvu.le) (by linarith)) (by linarith)
  have : (v - u) * (m * (x ^ 2 + a) - x) ≤ 0 := by rw [key]; linarith
  have := (mul_nonpos_iff.mp this)
  rcases this with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · linarith

/-- For `g : ℝ → ℝ`,
`∑_{m, m' < 6} g (m - m') = ∑_{j = 0}^{5} (6 - j) (g j + g (-j)) - 6 g 0`. -/
private theorem sum_range_six_sub (g : ℝ → ℝ) :
    ∑ m ∈ Finset.range 6, ∑ m' ∈ Finset.range 6, g ((m : ℝ) - m') =
      6 * g 0 + 5 * (g 1 + g (-1)) + 4 * (g 2 + g (-2)) + 3 * (g 3 + g (-3)) +
        2 * (g 4 + g (-4)) + (g 5 + g (-5)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num
  ring

/-! ### Numerical constants -/

private theorem log_pi_gt : 143 / 125 < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound' (x := 18 / 125) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  have h3 : Real.exp (143 / 125) = Real.exp 1 * Real.exp (18 / 125) := by
    rw [← Real.exp_add]; norm_num
  have h4 : ∑ m ∈ Finset.range 3, (18 / 125 : ℝ) ^ m / (m.factorial) +
      (18 / 125) ^ 3 * (3 + 1) / ((Nat.factorial 3) * 3) < 11551 / 10000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have h5 := Real.pi_gt_d2
  rw [h3]
  have h6 : Real.exp (18 / 125) < 11551 / 10000 := by
    push_cast at h2 h4 ⊢
    linarith
  calc Real.exp 1 * Real.exp (18 / 125) < 2.7182818286 * (11551 / 10000) := by
        apply mul_lt_mul'' h1 h6 (Real.exp_pos _).le (Real.exp_pos _).le
    _ < 3.14 := by norm_num
    _ < Real.pi := h5

private theorem log_le_half_sub_inv {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ (y - y⁻¹) / 2 := by
  rcases hy.eq_or_lt with rfl | hy'
  · simp
  · exact (Real.log_lt_half_sub_inv hy').le

private theorem exp_half_ge : 13 / 8 ≤ Real.exp (1 / 2) := by
  have := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
  linarith

private theorem exp_one_ge : 2718 / 1000 ≤ Real.exp 1 := by
  have := Real.exp_one_gt_d9; linarith

private theorem exp_five_halves_ge : 12 ≤ Real.exp (5 / 2) := by
  have h : Real.exp (5 / 2) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [h]
  have h1 := exp_one_ge
  have h2 := exp_half_ge
  have h3 : (12 : ℝ) ≤ 2718 / 1000 * (2718 / 1000) * (13 / 8) := by norm_num
  calc (12 : ℝ) ≤ 2718 / 1000 * (2718 / 1000) * (13 / 8) := h3
    _ ≤ Real.exp 1 * Real.exp 1 * Real.exp (1 / 2) := by gcongr

private theorem exp_three_halves_ge : 2718 / 1000 * (13 / 8) ≤ Real.exp (3 / 2) := by
  have h : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  rw [h]
  gcongr
  · exact exp_one_ge
  · exact exp_half_ge

private theorem exp_two_ge : 2718 / 1000 * (2718 / 1000) ≤ Real.exp 2 := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h]
  gcongr <;> exact exp_one_ge

/-! ### Bounds for large heights (`log t ≥ 5 / 2`) -/

/-- For `1 ≤ x ≤ X`, `log x - 1 / (2 x) ≤ X / 2 - 1 / X`. -/
private theorem log_sub_le_of_le {x X : ℝ} (hx : 1 ≤ x) (hxX : x ≤ X) :
    Real.log x - 1 / (2 * x) ≤ X / 2 - 1 / X := by
  have h1 := log_le_half_sub_inv hx
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X := by linarith
  have h2 : 1 / X ≤ 1 / x := one_div_le_one_div_of_le hx0 hxX
  have h3 : (x - x⁻¹) / 2 - 1 / (2 * x) = x / 2 - 1 / x := by field_simp; ring
  linarith

/-- For `L ≥ 5 / 2`, real `j`, `τ = j (1 / 10) / L` and `σ = 1 + (3 / 25) / L`,
`F(σ + iτ) ≤ L A + B` with `A = (3 / 25) / ((3 / 25) ^ 2 + j ^ 2 / 100)` and
`B = ((381 / 250) / 2 - 250 / 381 + j ^ 2 / 100 / (25 / 2)) / 2 - log π / 2`. -/
private theorem bound_large_zero {L : ℝ} (hL : 5 / 2 ≤ L) (j τ : ℝ) (hτ : τ = j * (1 / 10 / L)) :
    negReLogDeriv (((1 + 3 / 25 / L : ℝ) : ℂ) + (τ : ℂ) * I) ≤
      L * (3 / 25 / ((3 / 25) ^ 2 + j ^ 2 * (1 / 10) ^ 2)) +
        ((381 / 250) / 2 - 1 / (381 / 250) + j ^ 2 * (1 / 10) ^ 2 / (2 * (5 / 2) ^ 2)) / 2 -
          Real.log Real.pi / 2 := by
  have hL0 : 0 < L := by linarith
  have hδL : 0 < 3 / 25 / L := by positivity
  have hσ : 1 < 1 + 3 / 25 / L := by linarith
  have h1 := negReLogDeriv_le_ofReal hσ τ
  have h2 := gammaPart_le_near hσ τ
  have hx1 : 1 ≤ (1 + 3 / 25 / L) / 2 + 1 := by linarith
  have hxX : (1 + 3 / 25 / L) / 2 + 1 ≤ 381 / 250 := by
    have : 3 / 25 / L ≤ 3 / 25 / (5 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
    linarith
  have h3 := log_sub_le_of_le hx1 hxX
  have h4 : τ ^ 2 ≤ j ^ 2 * (1 / 10) ^ 2 / (5 / 2) ^ 2 := by
    have hL2 : (5 / 2 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
    have e : τ ^ 2 = j ^ 2 * (1 / 10) ^ 2 / L ^ 2 := by rw [hτ]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hL2
  have hd : (3 / 25 : ℝ) ^ 2 + j ^ 2 * (1 / 10) ^ 2 ≠ 0 := by positivity
  have h5 : (1 + 3 / 25 / L - 1) / ((1 + 3 / 25 / L - 1) ^ 2 + τ ^ 2) =
      L * (3 / 25 / ((3 / 25) ^ 2 + j ^ 2 * (1 / 10) ^ 2)) := by
    have e : (1 + 3 / 25 / L - 1) ^ 2 + τ ^ 2 = ((3 / 25) ^ 2 + j ^ 2 * (1 / 10) ^ 2) / L ^ 2 := by
      rw [hτ]; field_simp; ring
    rw [e, show (1 + 3 / 25 / L - 1) = 3 / 25 / L by ring]
    field_simp
  rw [h5] at h1
  have h6 : j ^ 2 * (1 / 10) ^ 2 / (2 * (5 / 2) ^ 2) = (j ^ 2 * (1 / 10) ^ 2 / (5 / 2) ^ 2)
      / 2 := by
    ring
  rw [h6]
  linarith

/-- For real `τ`, `F(17 / 10 + iτ) ≤ 10 / 7 + ((37 / 20) / 2 - 20 / 37) / 2 - log π / 2`. -/
private theorem negReLogDeriv_seventeen_tenths_le (τ : ℝ) :
    negReLogDeriv (((17 / 10 : ℝ) : ℂ) + (τ : ℂ) * I) ≤
      10 / 7 + ((37 / 20) / 2 - 1 / (37 / 20)) / 2 - Real.log Real.pi / 2 := by
  have h1 := negReLogDeriv_le_re (s := ((17 / 10 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp; norm_num)
  have hre : (((17 / 10 : ℝ) : ℂ) + (τ : ℂ) * I).re = 17 / 10 := by simp
  rw [hre] at h1
  have e : ((17 / 10 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = ((17 / 10 : ℝ) : ℂ) := by simp
  have h2 := negReLogDeriv_le_ofReal (σ := 17 / 10) (by norm_num) 0
  have h3 := gammaPart_le_near (σ := 17 / 10) (by norm_num) 0
  rw [e] at h2 h3
  have h4 := log_sub_le_of_le (x := 17 / 10 / 2 + 1) (X := 37 / 20) (by norm_num) (by norm_num)
  have h5 : (17 / 10 - 1 : ℝ) / ((17 / 10 - 1) ^ 2 + 0 ^ 2) = 10 / 7 := by norm_num
  rw [h5] at h2
  have h6 : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
  rw [h6, add_zero] at h3
  linarith

/-- `logHalfBound 1 = -6931471803 / 10 ^ 10`, `logHalfBound 2 = 0`, `logHalfBound 3 = 5 / 12`,
and `logHalfBound k = 6931471808 / 10 ^ 10` for every other `k`. -/
private noncomputable def logHalfBound : ℕ → ℝ
  | 1 => -6931471803 / 10 ^ 10
  | 2 => 0
  | 3 => 5 / 12
  | _ => 6931471808 / 10 ^ 10

/-- `log (k / 2) ≤ logHalfBound k` for `1 ≤ k ≤ 4`. -/
private theorem log_k_half_le (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    Real.log (k / 2) ≤ logHalfBound k := by
  interval_cases k
  · simp only [logHalfBound, Nat.cast_one]
    rw [one_div, Real.log_inv]
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  · simp [logHalfBound]
  · simp only [logHalfBound]
    have := log_le_half_sub_inv (y := 3 / 2) (by norm_num)
    norm_num at this ⊢; linarith
  · simp only [logHalfBound]
    norm_num
    have := Real.log_two_lt_d9; norm_num at this; linarith

/-- For `1 < σ ≤ 21 / 20` and real `τ`, every zero `u` of `ξ` satisfies
`(2 / 5) K(17 / 10 + iτ, u) ≤ K(σ + iτ, u)`. -/
private theorem stechkin_hyp {σ τ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 21 / 20) :
    ∀ u, riemannXi u = 0 → 2 / 5 * pairKernel (((17 / 10 : ℝ) : ℂ) + (τ : ℂ) * I) u ≤
      pairKernel ((σ : ℂ) + (τ : ℂ) * I) u := by
  intro u hu
  obtain ⟨h0, h1⟩ := riemannXi_mem_strip hu
  rw [pairKernel_eq, pairKernel_eq]
  exact kernel_stechkin hσ hσ' h0.le h1.le

/-- Let `L ≥ 5 / 2`, `t ≥ 12` with `log t = L`, `1 ≤ k ≤ 4`, `|j| ≤ 5`,
`τ = k t + j (1 / 10) / L` and `σ = 1 + (3 / 25) / L`. Then
`Re (1 / (σ + iτ - 1)) - (2 / 5) Re (1 / (17 / 10 + iτ - 1))` plus
`G(σ + iτ) - (2 / 5) G(17 / 10 + iτ)` is at most `P + (3 / 10) Q + (9 / 10) / (12 k - 1 / 5)`,
where `P = (6 / 125) / (12 k - 1 / 5) ^ 2` and
`Q = L + logHalfBound k + 1 / (60 k) + 2 (381 / 250) ^ 2 / (12 k - 1 / 5) ^ 2 - log π`. -/
private theorem rhs_large_le {L t : ℝ} (hL : 5 / 2 ≤ L) (ht : 12 ≤ t) (hLt : Real.log t = L)
    {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {j : ℝ} (hj : |j| ≤ 5) (τ : ℝ)
    (hτ : τ = k * t + j * (1 / 10 / L)) :
    (1 / (((1 + 3 / 25 / L : ℝ) : ℂ) + (τ : ℂ) * I - 1)).re -
        2 / 5 * (1 / (((17 / 10 : ℝ) : ℂ) + (τ : ℂ) * I - 1)).re +
      (gammaPart (((1 + 3 / 25 / L : ℝ) : ℂ) + (τ : ℂ) * I) -
        2 / 5 * gammaPart (((17 / 10 : ℝ) : ℂ) + (τ : ℂ) * I)) ≤
      (3 / 25 / (5 / 2)) / (12 * k - 1 / 5) ^ 2 +
        ((1 - 2 / 5) / 2 * (L + logHalfBound k + 5 * (1 / 10) / (5 / 2 * (k * 12)) +
          2 * (381 / 250) ^ 2 / (12 * k - 1 / 5) ^ 2 - Real.log Real.pi) +
        (1 / 2 + 2 / 5) / (12 * k - 1 / 5)) := by
  have hL0 : 0 < L := by linarith
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk4' : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hη : 0 < 1 / 10 / L := by positivity
  have hηle : 1 / 10 / L ≤ 1 / 10 / (5 / 2) := div_le_div_of_nonneg_left (by norm_num) (by
      norm_num) hL
  have hjη : |j * (1 / 10 / L)| ≤ 1 / 5 := by
    rw [abs_mul, abs_of_pos hη]
    calc |j| * (1 / 10 / L) ≤ 5 * (1 / 10 / (5 / 2)) :=
          mul_le_mul hj hηle hη.le (by norm_num)
      _ = 1 / 5 := by norm_num
  have hτmin : 12 * k - 1 / 5 ≤ τ := by
    rw [hτ]
    have := neg_abs_le (j * (1 / 10 / L))
    nlinarith
  have hτmin0 : 0 < 12 * (k : ℝ) - 1 / 5 := by linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le hτmin0 hτmin
  have hσ1_aux : 0 < 3 / 25 / L := by positivity
  have hσ1 : 1 < 1 + 3 / 25 / L := by linarith
  have hσle : 1 + 3 / 25 / L ≤ 17 / 10 := by
    have : 3 / 25 / L ≤ 3 / 25 / (5 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
    linarith
  -- the pole terms
  have hR1 : (1 / (((1 + 3 / 25 / L : ℝ) : ℂ) + (τ : ℂ) * I - 1)).re ≤
      (3 / 25 / (5 / 2)) / (12 * k - 1 / 5) ^ 2 := by
    rw [one_div_sub_one_re]
    have hσm : 1 + 3 / 25 / L - 1 = 3 / 25 / L := by ring
    rw [hσm]
    have hpos : 0 < 3 / 25 / L := by positivity
    calc 3 / 25 / L / ((3 / 25 / L) ^ 2 + τ ^ 2) ≤ 3 / 25 / L / τ ^ 2 :=
          div_le_div_of_nonneg_left hpos.le (by positivity) (by nlinarith [sq_nonneg (3 / 25 / L)])
      _ ≤ (3 / 25 / (5 / 2)) / (12 * k - 1 / 5) ^ 2 := by
          apply div_le_div₀ (by norm_num) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL)
            (by positivity)
          exact pow_le_pow_left₀ hτmin0.le hτmin 2
  have hR2 : 0 ≤ (1 / (((17 / 10 : ℝ) : ℂ) + (τ : ℂ) * I - 1)).re := by
    rw [one_div_sub_one_re]; positivity
  -- the Gamma terms
  have hG := gammaPart_sub_le (σ := 1 + 3 / 25 / L) (σ₁ := 17 / 10) (τ := τ) (κ := 2 / 5) hσ1 hσle
    hτ0.ne' (by norm_num)
  rw [abs_of_pos hτ0, log_norm_half_add_one hτ0.ne', abs_of_pos hτ0] at hG
  set x := (1 + 3 / 25 / L) / 2 + 1 with hx
  have hxM : x ≤ 381 / 250 := by
    have : 3 / 25 / L ≤ 3 / 25 / (5 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
    rw [hx]; linarith
  have hx0 : 0 < x := by rw [hx]; positivity
  have hlog1 : Real.log (1 + 4 * x ^ 2 / τ ^ 2) / 2 ≤ 2 * (381 / 250) ^ 2 / (12 * k - 1 / 5)
      ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (x := 1 + 4 * x ^ 2 / τ ^ 2) (by positivity)
    have h2 : 4 * x ^ 2 / τ ^ 2 ≤ 4 * (381 / 250) ^ 2 / (12 * k - 1 / 5) ^ 2 := by
      apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
      exact pow_le_pow_left₀ hτmin0.le hτmin 2
    have h3 : 4 * (381 / 250) ^ 2 / (12 * (k : ℝ) - 1 / 5) ^ 2 =
        2 * (2 * (381 / 250) ^ 2 / (12 * (k : ℝ) - 1 / 5) ^ 2) := by ring
    linarith
  have hlog2 : Real.log (τ / 2) ≤ L + logHalfBound k + 5 * (1 / 10) / (5 / 2 * (k * 12)) := by
    have ht0 : 0 < t := by linarith
    have hkt : 0 < (k : ℝ) * t := by positivity
    set v := j * (1 / 10 / L) / (k * t) with hv
    have hv1 : -1 < v := by
      have : |v| ≤ 1 / 5 / (k * t) := by
        rw [hv, abs_div, abs_of_pos hkt]
        exact div_le_div_of_nonneg_right hjη hkt.le
      have h2 : 1 / 5 / (k * t) ≤ 1 / 5 / 12 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        nlinarith
      have := neg_abs_le v
      linarith
    have hsplit : τ / 2 = (k / 2) * (t * (1 + v)) := by
      rw [hv, hτ]; field_simp
    have h1v : 0 < 1 + v := by linarith
    rw [hsplit, Real.log_mul (by positivity) (by positivity), Real.log_mul ht0.ne' h1v.ne', hLt]
    have h3 := Real.log_le_sub_one_of_pos h1v
    have h4 := log_k_half_le k hk1 hk4
    have h5 : v ≤ 5 * (1 / 10) / (5 / 2 * (k * 12)) := by
      have h6 : v ≤ |v| := le_abs_self v
      have h7 : |v| ≤ 1 / 5 / (k * t) := by
        rw [hv, abs_div, abs_of_pos hkt]
        exact div_le_div_of_nonneg_right hjη hkt.le
      have h8 : 1 / 5 / (k * t) ≤ 5 * (1 / 10) / (5 / 2 * (k * 12)) := by
        rw [div_le_div_iff₀ hkt (by positivity)]
        nlinarith
      linarith
    linarith
  have hτinv : (1 / 2 + 2 / 5) / τ ≤ (1 / 2 + 2 / 5) / (12 * k - 1 / 5) :=
    div_le_div_of_nonneg_left (by norm_num) hτmin0 hτmin
  have hcoef : (0 : ℝ) ≤ (1 - 2 / 5) / 2 := by norm_num
  have hmain : (1 - 2 / 5) / 2 * (Real.log (τ / 2) + Real.log (1 + 4 * x ^ 2 / τ ^ 2) / 2 -
      Real.log Real.pi) ≤ (1 - 2 / 5) / 2 * (L + logHalfBound k +
        5 * (1 / 10) / (5 / 2 * (k * 12)) + 2 * (381 / 250) ^ 2 / (12 * k - 1 / 5) ^ 2 -
        Real.log Real.pi) := by
    apply mul_le_mul_of_nonneg_left _ hcoef
    linarith
  linarith

/-- Let `L ≥ 5 / 2`, `1 - (1000 / 8463) / L < β < 1`, `|j| ≤ 5`, `σ = 1 + (3 / 25) / L`,
`τ = t + j (1 / 10) / L` and `x = 3 / 25 + (1 - β) L`. Then
`K(σ + iτ, β + it) - (2 / 5) K(17 / 10 + iτ, β + it)` is at least
`L x / (x ^ 2 + j ^ 2 / 100) + 1 / ((131 / 125) ^ 2 + 1 / 25) - (2 / 5) (10 / 7 + 1 / y)` with
`y = 17 / 10 - (1000 / 8463) / (5 / 2)`. -/
private theorem zero_kernel_large {L β t : ℝ} (hL : 5 / 2 ≤ L) (hβ1 : β < 1)
    (hβ : 1 - 1000 / 8463 / L < β) {j : ℝ} (hj : |j| ≤ 5) :
    L * ((3 / 25 + (1 - β) * L) / ((3 / 25 + (1 - β) * L) ^ 2 + j ^ 2 * (1 / 10) ^ 2)) +
        1 / ((131 / 125) ^ 2 + 1 / 25) - 2 / 5 * (10 / 7 + 1 / (17 / 10 - 1000 / 8463 / (5 / 2))) ≤
      pairKernel (((1 + 3 / 25 / L : ℝ) : ℂ) + ((t + j * (1 / 10 / L) : ℝ) : ℂ) * I) (β + t * I) -
        2 / 5 * pairKernel (((17 / 10 : ℝ) : ℂ) + ((t + j * (1 / 10 / L) : ℝ) : ℂ) * I)
          (β + t * I) := by
  have hL0 : 0 < L := by linarith
  rw [pairKernel_eq, pairKernel_eq]
  have hre : (β + t * I : ℂ).re = β := by simp
  have him : (β + t * I : ℂ).im = t := by simp
  rw [hre, him, show t + j * (1 / 10 / L) - t = j * (1 / 10 / L) by ring]
  simp only [kernel]
  set y := j * (1 / 10 / L) with hy
  have hy2 : y ^ 2 ≤ 1 / 25 := by
    have h1 : |y| ≤ 1 / 5 := by
      rw [hy, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 10 / L)]
      calc |j| * (1 / 10 / L) ≤ 5 * (1 / 10 / (5 / 2)) :=
            mul_le_mul hj (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL)
              (by positivity) (by norm_num)
        _ = 1 / 5 := by norm_num
    have := sq_abs y
    nlinarith [abs_nonneg y]
  -- first term
  have hfirst : (1 + 3 / 25 / L - β) / ((1 + 3 / 25 / L - β) ^ 2 + y ^ 2) =
      L * ((3 / 25 + (1 - β) * L) / ((3 / 25 + (1 - β) * L) ^ 2 + j ^ 2 * (1 / 10) ^ 2)) := by
    have hx : 0 < 3 / 25 + (1 - β) * L := by nlinarith
    have e1 : 1 + 3 / 25 / L - β = (3 / 25 + (1 - β) * L) / L := by field_simp; ring
    have e2 : y = j * (1 / 10) / L := by rw [hy]; ring
    rw [e1, e2]
    field_simp
  -- second term
  have hb1 : 1 ≤ 1 + 3 / 25 / L - 1 + β := by
    have : 1000 / 8463 / L ≤ 3 / 25 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
    linarith
  have hbU : 1 + 3 / 25 / L - 1 + β ≤ 131 / 125 := by
    have : 3 / 25 / L ≤ 3 / 25 / (5 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
    linarith
  have hsecond : 1 / ((131 / 125) ^ 2 + 1 / 25) ≤
      (1 + 3 / 25 / L - 1 + β) / ((1 + 3 / 25 / L - 1 + β) ^ 2 + y ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Stechkin terms
  have hA1 : (17 / 10 - β) / ((17 / 10 - β) ^ 2 + y ^ 2) ≤ 10 / 7 := by
    refine (div_sq_add_le_inv (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hB1 : (17 / 10 - 1 + β) / ((17 / 10 - 1 + β) ^ 2 + y ^ 2) ≤
      1 / (17 / 10 - 1000 / 8463 / (5 / 2)) := by
    have hβ' : 17 / 10 - 1000 / 8463 / (5 / 2) ≤ 17 / 10 - 1 + β := by
      have : 1000 / 8463 / L ≤ 1000 / 8463 / (5 / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
      linarith
    refine (div_sq_add_le_inv (by linarith)).trans ?_
    exact one_div_le_one_div_of_le (by norm_num) hβ'
  rw [hfirst]
  linarith

/-! ### The large heights: assembly -/

/-- The numbers `14379 / 10000`, `2448 / 1000`, `149 / 100`, `3 / 5`, `1 / 8` for
`k = 0, …, 4`, and `0` beyond; `sum_coeffLarge_cos` states
`∑_{k < 5} coeffLarge k cos (k θ) = (77 / 100 + (6 / 5) cos θ + (1 / 2) cos 2θ) ^ 2`. -/
private noncomputable def coeffLarge : ℕ → ℝ
  | 0 => 14379 / 10000
  | 1 => 2448 / 1000
  | 2 => 149 / 100
  | 3 => 3 / 5
  | 4 => 1 / 8
  | _ => 0

private theorem coeffLarge_nonneg (k : ℕ) : 0 ≤ coeffLarge k := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp [coeffLarge] <;> norm_num

private theorem cos_four_mul (θ : ℝ) : Real.cos (4 * θ) = 2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1 := by
  rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]

private theorem sum_coeffLarge_cos (θ : ℝ) :
    ∑ k ∈ Finset.range 5, coeffLarge k * Real.cos (k * θ) =
      (77 / 100 + 6 / 5 * Real.cos θ + 1 / 2 * Real.cos (2 * θ)) ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, zero_mul, Real.cos_zero, one_mul, coeffLarge]
  rw [Real.cos_three_mul, cos_four_mul, Real.cos_two_mul]
  ring

private theorem sum_coeffLarge_cos_nonneg (θ : ℝ) :
    0 ≤ ∑ k ∈ Finset.range 5, coeffLarge k * Real.cos (k * θ) := by
  rw [sum_coeffLarge_cos]; positivity

/-- `coefA x 0 j = (3 / 25) / ((3 / 25) ^ 2 + j ^ 2 / 100)`,
`coefA x 1 j = 3 / 10 - x / (x ^ 2 + j ^ 2 / 100)` and `coefA x k j = 3 / 10` for `k ≥ 2`. -/
private noncomputable def coefA (x : ℝ) (k : ℕ) (j : ℝ) : ℝ :=
  if k = 0 then 3 / 25 / ((3 / 25) ^ 2 + j ^ 2 * (1 / 10) ^ 2)
  else if k = 1 then (1 - 2 / 5) / 2 - x / (x ^ 2 + j ^ 2 * (1 / 10) ^ 2)
  else (1 - 2 / 5) / 2

/-- `coefE k = (2 / 5) c + (6 / 125) / (12 k - 1 / 5) ^ 2 + (3 / 10) Q + (9 / 10) / (12 k - 1 / 5)`,
where `c = 10 / 7 + ((37 / 20) / 2 - 20 / 37) / 2 - log π / 2` and
`Q = logHalfBound k + 1 / (60 k) + 2 (381 / 250) ^ 2 / (12 k - 1 / 5) ^ 2 - log π`. -/
private noncomputable def coefE (k : ℕ) : ℝ :=
  2 / 5 * (10 / 7 + ((37 / 20) / 2 - 1 / (37 / 20)) / 2 - Real.log Real.pi / 2) +
    ((3 / 25 / (5 / 2)) / (12 * k - 1 / 5) ^ 2 +
      ((1 - 2 / 5) / 2 * (logHalfBound k + 5 * (1 / 10) / (5 / 2 * (k * 12)) +
        2 * (381 / 250) ^ 2 / (12 * k - 1 / 5) ^ 2 - Real.log Real.pi) +
      (1 / 2 + 2 / 5) / (12 * k - 1 / 5)))

/-- `coefB 0 j = ((381 / 250) / 2 - 250 / 381 + j ^ 2 / 100 / (25 / 2)) / 2 - log π / 2`,
`coefB 1 j = coefE 1 - (1 / ((131 / 125) ^ 2 + 1 / 25) - (2 / 5) (10 / 7 + 1 / y))` with
`y = 17 / 10 - (1000 / 8463) / (5 / 2)`, and `coefB k j = coefE k` for `k ≥ 2`. -/
private noncomputable def coefB (k : ℕ) (j : ℝ) : ℝ :=
  if k = 0 then
    ((381 / 250) / 2 - 1 / (381 / 250) + j ^ 2 * (1 / 10) ^ 2 / (2 * (5 / 2) ^ 2)) / 2 -
      Real.log Real.pi / 2
  else if k = 1 then
    coefE 1 - (1 / ((131 / 125) ^ 2 + 1 / 25) - 2 / 5 * (10 / 7 + 1 / (17 / 10 - 1000 / 8463 / (5 /
        2))))
  else coefE k

/-- Let `L ≥ 5 / 2`, `t ≥ 12` with `log t = L`, and let `β + it` be a zero of `ξ` with
`1 - (1000 / 8463) / L < β < 1` and `Re (β + it) ≠ 1 / 2`. For `k < 5` and `|j| ≤ 5`,
`F(σ + i (k t + j η)) ≤ L coefA (3 / 25 + (1 - β) L) k j + coefB k j`, where
`σ = 1 + (3 / 25) / L` and `η = (1 / 10) / L`. -/
private theorem bound_large_term {L t β : ℝ} (hL : 5 / 2 ≤ L) (hLt : Real.log t = L)
    (ht : 12 ≤ t) (hβ1 : β < 1) (hβ : 1 - 1000 / 8463 / L < β)
    (hρ : riemannXi (β + t * I) = 0) (hρre : (β + t * I : ℂ).re ≠ 1 / 2)
    {k : ℕ} (hk : k < 5) {j : ℝ} (hj : |j| ≤ 5) :
    negReLogDeriv (((1 + 3 / 25 / L : ℝ) : ℂ) + (((k : ℝ) * t + j * (1 / 10 / L) : ℝ) : ℂ) * I) ≤
      L * coefA (3 / 25 + (1 - β) * L) k j + coefB k j := by
  have hL0 : 0 < L := by linarith
  have hσ1_aux : 0 < 3 / 25 / L := by positivity
  have hσ1 : 1 < 1 + 3 / 25 / L := by linarith
  have hσ2 : 1 + 3 / 25 / L ≤ 21 / 20 := by
    have : 3 / 25 / L ≤ 3 / 25 / (5 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
    linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · -- k = 0
    have h := bound_large_zero hL j ((((0 : ℕ) : ℝ) * t + j * (1 / 10 / L))) (by simp)
    simp only [coefA, coefB, ite_true]
    linarith
  · set τ := (k : ℝ) * t + j * (1 / 10 / L) with hτ
    have hK := stechkin_hyp (τ := τ) hσ1 hσ2
    have hs : 1 < (((1 + 3 / 25 / L : ℝ) : ℂ) + (τ : ℂ) * I).re := by simpa using hσ1
    have hs1 : 1 < (((17 / 10 : ℝ) : ℂ) + (τ : ℂ) * I).re := by simp; norm_num
    have hZ := negReLogDeriv_seventeen_tenths_le τ
    have hR := rhs_large_le hL ht hLt hk1 (by omega) hj τ rfl
    rcases Nat.eq_or_lt_of_le hk1 with hk1' | hk2
    · -- k = 1
      obtain rfl : k = 1 := hk1'.symm
      have h := negReLogDeriv_sub_le_of_zero hs hs1 hK hρ hρre
      have hτ1 : τ = t + j * (1 / 10 / L) := by rw [hτ]; push_cast; ring
      have hZK := zero_kernel_large (t := t) hL hβ1 hβ hj
      rw [← hτ1] at hZK
      simp only [coefA, coefB, coefE, one_ne_zero, ite_false, ite_true]
      simp only [Nat.cast_one] at hR ⊢
      linarith
    · -- k ≥ 2
      have h := negReLogDeriv_sub_le hs hs1 hK
      have hk0 : k ≠ 0 := by omega
      have hk1n : k ≠ 1 := by omega
      simp only [coefA, coefB, coefE, hk0, hk1n, ite_false]
      linarith

private theorem abs_natCast_sub_le_five {m m' : ℕ} (hm : m ∈ Finset.range 6) (hm' : m' ∈
    Finset.range 6) :
    |(m : ℝ) - m'| ≤ 5 := by
  rw [Finset.mem_range] at hm hm'
  have h1 : (m : ℝ) ≤ 5 := by exact_mod_cast (by omega : m ≤ 5)
  have h2 : (m' : ℝ) ≤ 5 := by exact_mod_cast (by omega : m' ≤ 5)
  rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m),
    (Nat.cast_nonneg m' : (0 : ℝ) ≤ m')]

/-- `∑_{k < 5} coeffLarge k ∑_{m, m' < 6} coefB k (m - m') < 0`. -/
private theorem sum_coefB_neg :
    ∑ k ∈ Finset.range 5, coeffLarge k * ∑ m ∈ Finset.range 6, ∑ m' ∈ Finset.range 6,
      coefB k ((m : ℝ) - m') < 0 := by
  have hpi := log_pi_gt
  have h6 := fun k => sum_range_six_sub (coefB k)
  simp only [h6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [coefB, coefE, coeffLarge, logHalfBound]
  norm_num
  linarith

/-- `gsum x = ∑_{j = 0}^{5} w_j x / (x ^ 2 + j ^ 2 / 100)` with `w = 6, 10, 8, 6, 4, 2`. -/
private noncomputable def gsum (x : ℝ) : ℝ :=
  6 * (x / (x ^ 2 + 0 ^ 2 * (1 / 10) ^ 2)) + 10 * (x / (x ^ 2 + 1 ^ 2 * (1 / 10) ^ 2)) +
    8 * (x / (x ^ 2 + 2 ^ 2 * (1 / 10) ^ 2)) + 6 * (x / (x ^ 2 + 3 ^ 2 * (1 / 10) ^ 2)) +
    4 * (x / (x ^ 2 + 4 ^ 2 * (1 / 10) ^ 2)) + 2 * (x / (x ^ 2 + 5 ^ 2 * (1 / 10) ^ 2))

/-- `psum u v = ∑_{j = 0}^{5} w_j min (u / (u ^ 2 + j ^ 2 / 100)) (v / (v ^ 2 + j ^ 2 / 100))`
with `w = 6, 10, 8, 6, 4, 2`. -/
private noncomputable def psum (u v : ℝ) : ℝ :=
  6 * min (u / (u ^ 2 + 0 ^ 2 * (1 / 10) ^ 2)) (v / (v ^ 2 + 0 ^ 2 * (1 / 10) ^ 2)) +
    10 * min (u / (u ^ 2 + 1 ^ 2 * (1 / 10) ^ 2)) (v / (v ^ 2 + 1 ^ 2 * (1 / 10) ^ 2)) +
    8 * min (u / (u ^ 2 + 2 ^ 2 * (1 / 10) ^ 2)) (v / (v ^ 2 + 2 ^ 2 * (1 / 10) ^ 2)) +
    6 * min (u / (u ^ 2 + 3 ^ 2 * (1 / 10) ^ 2)) (v / (v ^ 2 + 3 ^ 2 * (1 / 10) ^ 2)) +
    4 * min (u / (u ^ 2 + 4 ^ 2 * (1 / 10) ^ 2)) (v / (v ^ 2 + 4 ^ 2 * (1 / 10) ^ 2)) +
    2 * min (u / (u ^ 2 + 5 ^ 2 * (1 / 10) ^ 2)) (v / (v ^ 2 + 5 ^ 2 * (1 / 10) ^ 2))

/-- `constLarge = (14379 / 10000) gsum (3 / 25) + c` with
`c = 36 (3 / 10) (2448 / 1000 + 149 / 100 + 3 / 5 + 1 / 8)`. -/
private noncomputable def constLarge : ℝ :=
  14379 / 10000 * gsum (3 / 25) + 36 * ((1 - 2 / 5) / 2) * (2448 / 1000 + 149 / 100 + 3 / 5 + 1 / 8)

/-- For real `x`, `∑_{k < 5} coeffLarge k ∑_{m, m' < 6} coefA x k (m - m')` equals
`constLarge - (2448 / 1000) gsum x`. -/
private theorem sum_coefA_eq (x : ℝ) :
    ∑ k ∈ Finset.range 5, coeffLarge k * ∑ m ∈ Finset.range 6, ∑ m' ∈ Finset.range 6,
      coefA x k ((m : ℝ) - m') = constLarge - 2448 / 1000 * gsum x := by
  have h6 := fun k => sum_range_six_sub (coefA x k)
  simp only [h6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [coefA, coeffLarge, constLarge, gsum]
  norm_num
  ring

/-- **The piece bound**: `psum u v ≤ gsum x` for `0 < u ≤ x ≤ v`. -/
private theorem piece_bound {u v x : ℝ} (hu : 0 < u) (hux : u ≤ x) (hxv : x ≤ v) :
    psum u v ≤ gsum x := by
  have h0 := min_le_div_sq_add hu hux hxv (a := 0 ^ 2 * (1 / 10) ^ 2) (by positivity)
  have h1 := min_le_div_sq_add hu hux hxv (a := 1 ^ 2 * (1 / 10) ^ 2) (by positivity)
  have h2 := min_le_div_sq_add hu hux hxv (a := 2 ^ 2 * (1 / 10) ^ 2) (by positivity)
  have h3 := min_le_div_sq_add hu hux hxv (a := 3 ^ 2 * (1 / 10) ^ 2) (by positivity)
  have h4 := min_le_div_sq_add hu hux hxv (a := 4 ^ 2 * (1 / 10) ^ 2) (by positivity)
  have h5 := min_le_div_sq_add hu hux hxv (a := 5 ^ 2 * (1 / 10) ^ 2) (by positivity)
  simp only [psum, gsum]
  linarith

/-- For `3 / 25 ≤ x ≤ 3 / 25 + 1000 / 8463`,
`∑_{k < 5} coeffLarge k ∑_{m, m' < 6} coefA x k (m - m') < 0`. -/
private theorem sum_coefA_neg {x : ℝ} (hx0 : 3 / 25 ≤ x) (hx1 : x ≤ 3 / 25 + 1000 / 8463) :
    ∑ k ∈ Finset.range 5, coeffLarge k * ∑ m ∈ Finset.range 6, ∑ m' ∈ Finset.range 6,
      coefA x k ((m : ℝ) - m') < 0 := by
  rw [sum_coefA_eq]
  have hn0 : constLarge <
      2448 / 1000 * psum (3 / 25 + 125 * 0 / 8463) (3 / 25 + 125 * 1 / 8463) := by
    norm_num [constLarge, psum, gsum, min_def]
  have hn1 : constLarge <
      2448 / 1000 * psum (3 / 25 + 125 * 1 / 8463) (3 / 25 + 125 * 2 / 8463) := by
    norm_num [constLarge, psum, gsum, min_def]
  have hn2 : constLarge <
      2448 / 1000 * psum (3 / 25 + 125 * 2 / 8463) (3 / 25 + 125 * 3 / 8463) := by
    norm_num [constLarge, psum, gsum, min_def]
  have hn3 : constLarge <
      2448 / 1000 * psum (3 / 25 + 125 * 3 / 8463) (3 / 25 + 125 * 4 / 8463) := by
    norm_num [constLarge, psum, gsum, min_def]
  have hn4 : constLarge <
      2448 / 1000 * psum (3 / 25 + 125 * 4 / 8463) (3 / 25 + 125 * 5 / 8463) := by
    norm_num [constLarge, psum, gsum, min_def]
  have hn5 : constLarge <
      2448 / 1000 * psum (3 / 25 + 125 * 5 / 8463) (3 / 25 + 125 * 6 / 8463) := by
    norm_num [constLarge, psum, gsum, min_def]
  have hn6 : constLarge <
      2448 / 1000 * psum (3 / 25 + 125 * 6 / 8463) (3 / 25 + 125 * 7 / 8463) := by
    norm_num [constLarge, psum, gsum, min_def]
  have hn7 : constLarge <
      2448 / 1000 * psum (3 / 25 + 125 * 7 / 8463) (3 / 25 + 125 * 8 / 8463) := by
    norm_num [constLarge, psum, gsum, min_def]
  rcases le_or_gt x (3 / 25 + 125 * 1 / 8463) with h1 | h1
  · have := piece_bound (u := (3 / 25 + 125 * 0 / 8463)) (v := (3 / 25 + 125 * 1 / 8463)) (by
      norm_num) (by linarith) h1
    linarith
  rcases le_or_gt x (3 / 25 + 125 * 2 / 8463) with h2 | h2
  · have := piece_bound (u := (3 / 25 + 125 * 1 / 8463)) (v := (3 / 25 + 125 * 2 / 8463)) (by
      norm_num) (by linarith) h2
    linarith
  rcases le_or_gt x (3 / 25 + 125 * 3 / 8463) with h3 | h3
  · have := piece_bound (u := (3 / 25 + 125 * 2 / 8463)) (v := (3 / 25 + 125 * 3 / 8463)) (by
      norm_num) (by linarith) h3
    linarith
  rcases le_or_gt x (3 / 25 + 125 * 4 / 8463) with h4 | h4
  · have := piece_bound (u := (3 / 25 + 125 * 3 / 8463)) (v := (3 / 25 + 125 * 4 / 8463)) (by
      norm_num) (by linarith) h4
    linarith
  rcases le_or_gt x (3 / 25 + 125 * 5 / 8463) with h5 | h5
  · have := piece_bound (u := (3 / 25 + 125 * 4 / 8463)) (v := (3 / 25 + 125 * 5 / 8463)) (by
      norm_num) (by linarith) h5
    linarith
  rcases le_or_gt x (3 / 25 + 125 * 6 / 8463) with h6 | h6
  · have := piece_bound (u := (3 / 25 + 125 * 5 / 8463)) (v := (3 / 25 + 125 * 6 / 8463)) (by
      norm_num) (by linarith) h6
    linarith
  rcases le_or_gt x (3 / 25 + 125 * 7 / 8463) with h7 | h7
  · have := piece_bound (u := (3 / 25 + 125 * 6 / 8463)) (v := (3 / 25 + 125 * 7 / 8463)) (by
      norm_num) (by linarith) h7
    linarith
  · have := piece_bound (x := x) (u := (3 / 25 + 125 * 7 / 8463)) (v := (3 / 25 + 125 * 8 / 8463))
      (by norm_num) (by linarith) (by linarith)
    linarith

private theorem sum_split (L : ℝ) (a : ℕ → ℝ) (A B : ℕ → ℝ → ℝ) :
    ∑ k ∈ Finset.range 5, ∑ m ∈ Finset.range 6, ∑ m' ∈ Finset.range 6,
      a k * (L * A k ((m : ℝ) - m') + B k ((m : ℝ) - m')) =
    L * ∑ k ∈ Finset.range 5, a k * ∑ m ∈ Finset.range 6, ∑ m' ∈ Finset.range 6,
        A k ((m : ℝ) - m') +
      ∑ k ∈ Finset.range 5, a k * ∑ m ∈ Finset.range 6, ∑ m' ∈ Finset.range 6,
        B k ((m : ℝ) - m') := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun m' _ => ?_
  ring

/-- **No zero for large heights.** If `t > 0`, `log t ≥ 5 / 2` and
`1 - 1 / (8.463 log t) < β < 1`, then `β + i t` is not a zero of `ξ`. -/
private theorem no_zero_large {β t : ℝ} (ht0 : 0 < t) (hL : 5 / 2 ≤ Real.log t) (hβ1 : β < 1)
    (hβ : 1 - 1000 / 8463 / Real.log t < β) (hρ : riemannXi (β + t * I) = 0) : False := by
  set L := Real.log t with hLdef
  have hL0 : 0 < L := by linarith
  have ht12 : 12 ≤ t := by
    have h1 := exp_five_halves_ge
    have h2 : Real.exp (5 / 2) ≤ Real.exp L := Real.exp_le_exp.mpr hL
    rw [hLdef, Real.exp_log ht0] at h2
    linarith
  have hlam : 1000 / 8463 / L ≤ 1000 / 8463 / (5 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hρre : (β + t * I : ℂ).re ≠ 1 / 2 := by
    have : (β + t * I : ℂ).re = β := by simp
    rw [this]; intro h; linarith
  have hσ1_aux : 0 < 3 / 25 / L := by positivity
  have hσ1 : 1 < 1 + 3 / 25 / L := by linarith
  have hpos := sum_negReLogDeriv_nonneg (σ := 1 + 3 / 25 / L) (t := t) (η := 1 / 10 / L) hσ1
    coeffLarge sum_coeffLarge_cos_nonneg 5
  change 0 ≤ ∑ k ∈ Finset.range 5, ∑ m ∈ Finset.range 6, ∑ m' ∈ Finset.range 6,
      coeffLarge k * negReLogDeriv (((1 + 3 / 25 / L : ℝ) : ℂ) +
        (((k : ℝ) * t + ((m : ℝ) - m') * (1 / 10 / L) : ℝ) : ℂ) * I) at hpos
  have hle : ∑ k ∈ Finset.range 5, ∑ m ∈ Finset.range 6, ∑ m' ∈ Finset.range 6,
      coeffLarge k * negReLogDeriv (((1 + 3 / 25 / L : ℝ) : ℂ) +
        (((k : ℝ) * t + ((m : ℝ) - m') * (1 / 10 / L) : ℝ) : ℂ) * I) ≤
      ∑ k ∈ Finset.range 5, ∑ m ∈ Finset.range 6, ∑ m' ∈ Finset.range 6,
        coeffLarge k * (L * coefA (3 / 25 + (1 - β) * L) k ((m : ℝ) - m') +
          coefB k ((m : ℝ) - m')) := by
    refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m hm =>
      Finset.sum_le_sum fun m' hm' => ?_
    exact mul_le_mul_of_nonneg_left (bound_large_term hL rfl ht12 hβ1 hβ hρ hρre
      (Finset.mem_range.mp hk) (abs_natCast_sub_le_five hm hm')) (coeffLarge_nonneg k)
  rw [sum_split] at hle
  have hA := sum_coefA_neg (x := 3 / 25 + (1 - β) * L) (by nlinarith) (by
    have : (1 - β) * L < 1000 / 8463 := by
      have h := hβ
      rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add'] at h
      rw [lt_div_iff₀ hL0] at h
      linarith
    linarith)
  have hB := sum_coefB_neg
  have := mul_neg_of_pos_of_neg hL0 hA
  linarith

/-! ### Small heights (`log 2 ≤ log t ≤ 5 / 2`) -/

/-- The coefficients `3`, `4`, `1` of `3 + 4 cos θ + cos 2θ`, and `0` beyond. -/
private noncomputable def coeffSmall : ℕ → ℝ
  | 0 => 3
  | 1 => 4
  | 2 => 1
  | _ => 0

private theorem sum_coeffSmall_cos_nonneg (θ : ℝ) :
    0 ≤ ∑ k ∈ Finset.range 5, coeffSmall k * Real.cos (k * θ) := by
  have h : ∑ k ∈ Finset.range 5, coeffSmall k * Real.cos (k * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_mul, Real.cos_zero, one_mul, coeffSmall]
    rw [Real.cos_two_mul]
    ring
  rw [h]; positivity

/-- `log (1 + u) / 2 ≤ u (2 + u) / (4 (1 + u))` for `u ≥ 0`. -/
private theorem log_one_add_div_two_le {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) / 2 ≤ u * (2 + u) / (4 * (1 + u)) := by
  have h := log_le_half_sub_inv (y := 1 + u) (by linarith)
  have e : (1 + u - (1 + u)⁻¹) / 2 = u * (2 + u) / (2 * (1 + u)) := by field_simp; ring
  rw [e] at h
  have e2 : u * (2 + u) / (4 * (1 + u)) = u * (2 + u) / (2 * (1 + u)) / 2 := by field_simp; ring
  rw [e2]
  linarith

private theorem mono_phi {u U : ℝ} (hu : 0 ≤ u) (huU : u ≤ U) :
    u * (2 + u) / (4 * (1 + u)) ≤ U * (2 + U) / (4 * (1 + U)) := by
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [mul_nonneg hu (sub_nonneg.mpr huU), mul_nonneg (mul_nonneg hu hu) (sub_nonneg.mpr huU)]

/-- `phiSmall La ta k = u (2 + u) / (4 (1 + u))` with
`u = 4 (3 / 2 + 1 / (4 La)) ^ 2 / (k ta) ^ 2`. -/
private noncomputable def phiSmall (La ta k : ℝ) : ℝ :=
  (4 * (3 / 2 + 1 / 2 / (2 * La)) ^ 2 / (k * ta) ^ 2) *
    (2 + 4 * (3 / 2 + 1 / 2 / (2 * La)) ^ 2 / (k * ta) ^ 2) /
    (4 * (1 + 4 * (3 / 2 + 1 / 2 / (2 * La)) ^ 2 / (k * ta) ^ 2))

/-- Let `log t = L`, `0 < La ≤ L`, `0 < ta ≤ t`, `k ≥ 1` and `σ = 1 + (1 / 2) / L`. Then
`Re (1 / (σ + ikt - 1)) + G(σ + ikt)` is at most
`A + (1 / 2) (L + log (k / 2) + phiSmall La ta k - log π) + 1 / 2 / (k ta)`, where
`A = (1 / 2 / La) / (k ta) ^ 2`. -/
private theorem bound_small_pos {L t La ta : ℝ} (hLt : Real.log t = L) (hLa0 : 0 < La) (hLa : La ≤
    L)
    (hta0 : 0 < ta) (hta : ta ≤ t) {k : ℕ} (hk1 : 1 ≤ k) :
    (1 / (((1 + 1 / 2 / L : ℝ) : ℂ) + (((k : ℝ) * t : ℝ) : ℂ) * I - 1)).re +
        gammaPart (((1 + 1 / 2 / L : ℝ) : ℂ) + (((k : ℝ) * t : ℝ) : ℂ) * I) ≤
      (1 / 2 / La) / (k * ta) ^ 2 + (1 / 2 * (L + Real.log (k / 2) + phiSmall La ta k -
        Real.log Real.pi) + 1 / 2 / (k * ta)) := by
  have hL0 : 0 < L := by linarith
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have ht0 : 0 < t := by linarith
  have hkt : 0 < (k : ℝ) * t := by positivity
  have hkta : (k : ℝ) * ta ≤ k * t := by gcongr
  have hσ1_aux : 0 < 1 / 2 / L := by positivity
  have hσ1 : 1 < 1 + 1 / 2 / L := by linarith
  -- pole term
  have hR : (1 / (((1 + 1 / 2 / L : ℝ) : ℂ) + (((k : ℝ) * t : ℝ) : ℂ) * I - 1)).re ≤
      (1 / 2 / La) / (k * ta) ^ 2 := by
    rw [one_div_sub_one_re, show 1 + 1 / 2 / L - 1 = 1 / 2 / L by ring]
    calc 1 / 2 / L / ((1 / 2 / L) ^ 2 + (k * t) ^ 2) ≤ 1 / 2 / L / (k * t) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith [sq_nonneg (1 / 2 / L)])
      _ ≤ (1 / 2 / La) / (k * ta) ^ 2 :=
          div_le_div₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hLa0 hLa)
            (by positivity) (pow_le_pow_left₀ (by positivity) hkta 2)
  -- Gamma term
  have hG := gammaPart_sub_le (σ := 1 + 1 / 2 / L) (σ₁ := 1 + 1 / 2 / L) (τ := (k : ℝ) * t)
    (κ := 0) hσ1 le_rfl hkt.ne' le_rfl
  simp only [zero_mul, sub_zero, add_zero, abs_of_pos hkt] at hG
  rw [log_norm_half_add_one hkt.ne', abs_of_pos hkt] at hG
  have hlog1 : Real.log ((k : ℝ) * t / 2) = L + Real.log (k / 2) := by
    rw [show (k : ℝ) * t / 2 = (k / 2) * t by ring, Real.log_mul (by positivity) ht0.ne', hLt]
    ring
  have hx : (1 + 1 / 2 / L) / 2 + 1 ≤ 3 / 2 + 1 / 2 / (2 * La) := by
    have : 1 / 2 / L ≤ 1 / 2 / La := div_le_div_of_nonneg_left (by norm_num) hLa0 hLa
    have e : 1 / 2 / (2 * La) = (1 / 2 / La) / 2 := by field_simp
    rw [e]; linarith
  have hx0 : 0 ≤ (1 + 1 / 2 / L) / 2 + 1 := by positivity
  have hu : 4 * ((1 + 1 / 2 / L) / 2 + 1) ^ 2 / ((k : ℝ) * t) ^ 2 ≤
      4 * (3 / 2 + 1 / 2 / (2 * La)) ^ 2 / (k * ta) ^ 2 :=
    div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_left₀ (by positivity) hkta
        2)
  have hlog2 := log_one_add_div_two_le (u := 4 * ((1 + 1 / 2 / L) / 2 + 1) ^ 2 / ((k : ℝ) * t) ^ 2)
    (by positivity)
  have hphi := mono_phi (by positivity) hu
  have hinv : 1 / 2 / ((k : ℝ) * t) ≤ 1 / 2 / (k * ta) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hkta
  have hG' : 1 / 2 * (Real.log ((k : ℝ) * t / 2) +
      Real.log (1 + 4 * ((1 + 1 / 2 / L) / 2 + 1) ^ 2 / ((k : ℝ) * t) ^ 2) / 2 - Real.log Real.pi) ≤
      1 / 2 * (L + Real.log (k / 2) + phiSmall La ta k - Real.log Real.pi) := by
    rw [hlog1, phiSmall]; linarith
  linarith

/-- `constSmall La ta = 3 c₀ + 4 c₁ + c₂`, where `x = 3 / 2 + 1 / (4 La)`,
`c₀ = (x / 2 - 1 / x) / 2 - 143 / 250`,
`c₁ = A₁ + (1 / 2) (-6931471803 / 10 ^ 10 + phiSmall La ta 1 - 143 / 125) + B₁`,
`A₁ = (1 / 2 / La) / ta ^ 2`, `B₁ = 1 / 2 / ta - 1 / (1 + 1 / 2 / La)` and
`c₂ = (1 / 2 / La) / (2 ta) ^ 2 + (1 / 2) (phiSmall La ta 2 - 143 / 125) + 1 / 2 / (2 ta)`. -/
private noncomputable def constSmall (La ta : ℝ) : ℝ :=
  3 * (((3 / 2 + 1 / 2 / (2 * La)) / 2 - 1 / (3 / 2 + 1 / 2 / (2 * La))) / 2 - 143 / 125 / 2) +
  4 * ((1 / 2 / La) / ta ^ 2 + 1 / 2 * (-(6931471803 / 10 ^ 10) + phiSmall La ta 1 - 143 / 125) +
    1 / 2 / ta - 1 / (1 + 1 / 2 / La)) +
  ((1 / 2 / La) / (2 * ta) ^ 2 + 1 / 2 * (phiSmall La ta 2 - 143 / 125) + 1 / 2 / (2 * ta))

private theorem div_sq_add_zero_sq {a : ℝ} (ha : a ≠ 0) : a / (a ^ 2 + 0 ^ 2) = 1 / a := by
  rw [show a ^ 2 + 0 ^ 2 = a * a by ring, div_mul_eq_div_div, div_self ha]

/-- **No zero on a piece of small heights.** Let `69 / 100 ≤ La ≤ log t ≤ Lb`, `0 < ta ≤ t`
and `1 - (1000 / 8463) / log t < β < 1`. If `Lb c + constSmall La ta < 0`, where
`c = 3 / (1 / 2) + 4 (1 / 2) + 1 / 2 - 4 / (1 / 2 + 1000 / 8463)`, then `β + it` is not a zero
of `ξ`. -/
private theorem no_zero_small_piece {β t La Lb ta : ℝ} (hLa1 : 69 / 100 ≤ La)
    (hLa : La ≤ Real.log t) (hLb : Real.log t ≤ Lb) (hta0 : 0 < ta) (hta : ta ≤ t) (hβ1 : β < 1)
    (hβ : 1 - 1000 / 8463 / Real.log t < β) (hρ : riemannXi (β + t * I) = 0)
    (hnum : Lb * (3 / (1 / 2) + 4 * (1 / 2) + 1 / 2 - 4 / (1 / 2 + 1000 / 8463)) +
      constSmall La ta < 0) : False := by
  set L := Real.log t with hLdef
  have hLa0 : 0 < La := by linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 69 / 100 ≤ L := le_trans hLa1 hLa
  have hσ1_aux : 0 < 1 / 2 / L := by positivity
  have hσ1 : 1 < 1 + 1 / 2 / L := by linarith
  have hpi := log_pi_gt
  have hlog2 := Real.log_two_gt_d9
  have hlam : 1000 / 8463 / L < 1 / 5 := by
    rw [div_lt_iff₀ hL0]; linarith
  have hβ0 : 4 / 5 < β := by linarith
  have hpos := sum_negReLogDeriv_nonneg (σ := 1 + 1 / 2 / L) (t := t) (η := 0) hσ1
    coeffSmall sum_coeffSmall_cos_nonneg 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    mul_zero, add_zero, coeffSmall, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul] at hpos
  -- k = 0
  have e00 : (((1 + 1 / 2 / L : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) = ((1 + 1 / 2 / L : ℝ) : ℂ) := by simp
  have h0 := negReLogDeriv_le_ofReal hσ1 0
  have hG0 := gammaPart_le_near hσ1 0
  rw [e00] at h0 hG0
  rw [e00] at hpos
  have hσm : (1 + 1 / 2 / L - 1) = 1 / 2 / L := by ring
  rw [hσm, div_sq_add_zero_sq hσ1_aux.ne'] at h0
  have e0 : 1 / (1 / 2 / L) = L * (1 / (1 / 2)) := by field_simp
  rw [e0] at h0
  have hx1 : 1 ≤ (1 + 1 / 2 / L) / 2 + 1 := by linarith
  have hxX : (1 + 1 / 2 / L) / 2 + 1 ≤ 3 / 2 + 1 / 2 / (2 * La) := by
    have : 1 / 2 / L ≤ 1 / 2 / La := div_le_div_of_nonneg_left (by norm_num) hLa0 hLa
    have e : 1 / 2 / (2 * La) = (1 / 2 / La) / 2 := by field_simp
    rw [e]; linarith
  have hls := log_sub_le_of_le hx1 hxX
  have e02 : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
  rw [e02, add_zero] at hG0
  -- k = 1
  have hK : ∀ u, riemannXi u = 0 → 0 * pairKernel (((1 + 1 / 2 / L : ℝ) : ℂ) + ((t : ℝ) : ℂ) * I) u
      ≤
      pairKernel (((1 + 1 / 2 / L : ℝ) : ℂ) + ((t : ℝ) : ℂ) * I) u := fun u hu => by
    rw [zero_mul]; exact (re_one_div_add_re_one_div_pos (by simpa using hσ1) hu).le
  have hρre : (β + t * I : ℂ).re ≠ 1 / 2 := by
    have : (β + t * I : ℂ).re = β := by simp
    rw [this]; intro h; linarith
  have h1 := negReLogDeriv_sub_le_of_zero (s := ((1 + 1 / 2 / L : ℝ) : ℂ) + ((t : ℝ) : ℂ) * I)
    (s₁ := ((1 + 1 / 2 / L : ℝ) : ℂ) + ((t : ℝ) : ℂ) * I) (κ := 0) (by simpa using hσ1)
    (by simpa using hσ1) hK hρ hρre
  simp only [zero_mul, sub_zero] at h1
  have hb1 := bound_small_pos (k := 1) hLdef.symm hLa0 hLa hta0 hta le_rfl
  have hb2 := bound_small_pos (k := 2) hLdef.symm hLa0 hLa hta0 hta (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at hb1 hb2
  -- the zero
  have ha : 0 < 1 + 1 / 2 / L - β := by linarith
  have hb : 0 < 1 + 1 / 2 / L - 1 + β := by linarith
  have hpk : pairKernel (((1 + 1 / 2 / L : ℝ) : ℂ) + ((t : ℝ) : ℂ) * I) (β + t * I) =
      1 / (1 + 1 / 2 / L - β) + 1 / (1 + 1 / 2 / L - 1 + β) := by
    rw [pairKernel_eq]
    have hre : (β + t * I : ℂ).re = β := by simp
    have him : (β + t * I : ℂ).im = t := by simp
    rw [hre, him, sub_self]
    simp only [kernel]
    rw [div_sq_add_zero_sq ha.ne', div_sq_add_zero_sq hb.ne']
  have hz1 : L / (1 / 2 + 1000 / 8463) ≤ 1 / (1 + 1 / 2 / L - β) := by
    have hlam' : (1 - β) * L < 1000 / 8463 := by
      have h := hβ
      rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hL0] at h
      linarith
    have e : 1 + 1 / 2 / L - β = (1 / 2 + (1 - β) * L) / L := by field_simp; ring
    rw [e, one_div_div]
    exact div_le_div_of_nonneg_left hL0.le (by nlinarith) (by linarith)
  have hz2 : 1 / (1 + 1 / 2 / La) ≤ 1 / (1 + 1 / 2 / L - 1 + β) := by
    have hb' : 1 + 1 / 2 / L - 1 + β ≤ 1 + 1 / 2 / La := by
      have : 1 / 2 / L ≤ 1 / 2 / La := div_le_div_of_nonneg_left (by norm_num) hLa0 hLa
      linarith
    exact one_div_le_one_div_of_le hb hb'
  rw [hpk] at h1
  -- the log terms
  have hl1 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hl2 : Real.log ((2 : ℝ) / 2) = 0 := by norm_num
  rw [hl1] at hb1
  rw [hl2] at hb2
  -- combine
  have hC : (0 : ℝ) < 3 / (1 / 2) + 4 * (1 / 2) + 1 / 2 - 4 / (1 / 2 + 1000 / 8463) := by
    norm_num
  have h2 := negReLogDeriv_le (s := ((1 + 1 / 2 / L : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)
    (by simpa using hσ1)
  have hmain : L * (3 / (1 / 2) + 4 * (1 / 2) + 1 / 2 - 4 / (1 / 2 + 1000 / 8463)) ≤
      Lb * (3 / (1 / 2) + 4 * (1 / 2) + 1 / 2 - 4 / (1 / 2 + 1000 / 8463)) :=
    mul_le_mul_of_nonneg_right hLb hC.le
  simp only [constSmall] at hnum
  have e4 : L / (1 / 2 + 1000 / 8463) = L * (1 / (1 / 2 + 1000 / 8463)) := by ring
  rw [e4] at hz1
  linarith

private theorem le_of_le_log {t La : ℝ} (ht0 : 0 < t) (h : La ≤ Real.log t) : Real.exp La ≤ t :=
  (Real.le_log_iff_exp_le ht0).mp h

/-- **No zero for small heights.** If `2 ≤ t`, `log t ≤ 5 / 2` and
`1 - 1 / (8.463 log t) < β < 1`, then `β + i t` is not a zero of `ξ`. -/
private theorem no_zero_small {β t : ℝ} (ht2 : 2 ≤ t) (hL : Real.log t ≤ 5 / 2) (hβ1 : β < 1)
    (hβ : 1 - 1000 / 8463 / Real.log t < β) (hρ : riemannXi (β + t * I) = 0) : False := by
  have ht0 : 0 < t := by linarith
  have hlog : 69 / 100 ≤ Real.log t := by
    have h1 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
    have h2 := Real.log_two_gt_d9
    linarith
  rcases le_or_gt (Real.log t) 1 with h1 | h1
  · exact no_zero_small_piece (La := 69 / 100) (Lb := 1) (ta := 2) le_rfl hlog h1
      (by norm_num) ht2 hβ1 hβ hρ (by norm_num [constSmall, phiSmall])
  rcases le_or_gt (Real.log t) (3 / 2) with h2 | h2
  · have hta : 2718 / 1000 ≤ t := le_trans exp_one_ge (le_of_le_log ht0 h1.le)
    exact no_zero_small_piece (La := 1) (Lb := 3 / 2) (ta := 2718 / 1000) (by norm_num) h1.le
      h2 (by norm_num) hta hβ1 hβ hρ (by norm_num [constSmall, phiSmall])
  rcases le_or_gt (Real.log t) 2 with h3 | h3
  · have hta : 2718 / 1000 * (13 / 8) ≤ t := le_trans exp_three_halves_ge (le_of_le_log ht0 h2.le)
    exact no_zero_small_piece (La := 3 / 2) (Lb := 2) (ta := 2718 / 1000 * (13 / 8))
      (by norm_num) h2.le h3 (by norm_num) hta hβ1 hβ hρ (by norm_num [constSmall, phiSmall])
  · have hta : 2718 / 1000 * (2718 / 1000) ≤ t := le_trans exp_two_ge (le_of_le_log ht0 h3.le)
    exact no_zero_small_piece (La := 2) (Lb := 5 / 2) (ta := 2718 / 1000 * (2718 / 1000))
      (by norm_num) h3.le hL (by norm_num) hta hβ1 hβ hρ (by norm_num [constSmall, phiSmall])

/-- **The classical zero-free region of `ζ` with the constant `8.463`.** For every complex number
`s` with `2 ≤ |Im s|` and `1 - 1 / (8.463 log |Im s|) < Re s`, `ζ(s) ≠ 0`. -/
private theorem riemannZeta_ne_zero_of_one_sub_lt_re {s : ℂ} (ht : 2 ≤ |s.im|)
    (hσ : 1 - 1 / (8.463 * Real.log |s.im|) < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  by_cases hre : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hre hz
  push Not at hre
  wlog him : 0 < s.im generalizing s with H
  · have him' : s.im < 0 := by
      rcases lt_trichotomy s.im 0 with h | h | h
      · exact h
      · rw [h, abs_zero] at ht; norm_num at ht
      · exact absurd h him
    refine H (s := starRingEnd ℂ s) (by simpa using ht) (by simpa using hσ) ?_ (by simpa using hre)
      (by simpa using him')
    rw [riemannZeta_conj, hz, _root_.map_zero]
  set t := s.im with htdef
  set β := s.re with hβdef
  have ht2 : 2 ≤ t := by rwa [abs_of_pos him] at ht
  have hL0 : 0 < Real.log t := Real.log_pos (by linarith)
  have hβ : 1 - 1000 / 8463 / Real.log t < β := by
    rw [abs_of_pos him] at hσ
    have e : 1 / (8.463 * Real.log t) = 1000 / 8463 / Real.log t := by
      field_simp; norm_num
    rwa [e] at hσ
  have hβpos : 0 < β := by
    have : 1000 / 8463 / Real.log t < 1 := by
      have hl2 : (69 : ℝ) / 100 < Real.log t := by
        have h1 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
        have h2 := Real.log_two_gt_d9
        linarith
      rw [div_lt_iff₀ hL0]; linarith
    linarith
  have hs : s = β + t * I := (Complex.re_add_im s).symm
  have hξ : riemannXi (β + t * I) = 0 := by
    rw [← hs]; exact (MetaMathlibExt.riemannXi_eq_zero_and_order_eq hz hβpos).1
  rcases le_or_gt (Real.log t) (5 / 2) with hL | hL
  · exact no_zero_small ht2 hL hre hβ hξ
  · exact no_zero_large (by linarith) hL.le hre hβ hξ


/-- The constant `8.463` is admissible. -/
private theorem isAdmissibleConstant_8463 : IsAdmissibleConstant 8.463 :=
  ⟨by norm_num, fun _ hs => riemannZeta_ne_zero_of_one_sub_lt_re hs.1 hs.2⟩

/--
The statement that `classicalZeroFreeRegionConstant ≤ 8.463` (`upperBound_F2002`).

Mossinghoff and Trudgian (2015, Table 1) list Ford (2002) with R₀ = 8.463 for the classical
zero-free region σ > 1 − 1/(R₀ log|t|). Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867,
abstract) show "that the zeta-function has no zeros in the region σ ≥ 1 − 1/(5.558691 log|t|) for
|t| ≥ 2".

Source: K. Ford, Zero-free regions for the Riemann zeta function, in Number Theory for the
Millennium, II (Urbana, IL, 2000), A K Peters, 2002, 25–56; M. J. Mossinghoff and T. S. Trudgian,
Nonnegative trigonometric polynomials and a zero-free region for the Riemann zeta-function, J.
Number Theory 157 (2015), 329–349, https://doi.org/10.1016/j.jnt.2015.05.010, Table 1 (quoted from
arXiv:1410.3926); M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the
Riemann zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem upperBound_F2002_holds : upperBound_F2002 :=
  csInf_le ⟨0, fun _ hR => hR.1.le⟩ isAdmissibleConstant_8463

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted
