/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.LSeries.RiemannZetaLogDeriv
public import MathlibExt.NumberTheory.PrimeCounting.PrimeZetaTailBound
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs

import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine

/-!
# An upper bound for twisted prime sums with real coefficients

This file proves `MetaMathlibExt.re_sum_div_primes_cpow_le`: for $K \in \mathbb{R}$ with
$(2\pi)^{-1} \int_0^{2\pi} |\cos t - K|\,dt = 1 - K$, $0 < \alpha \le 1$, $|g(p)| \le 1$ for
every prime $p$, and $\lambda \in \mathbb{R}$ satisfying
$\sum_{p \le e^{1/\alpha}} (1 - g(p))/p = \lambda \sum_{p \le e^{1/\alpha}} 1/p$, the real part
of $\sum_{p \le e^{1/\alpha}} g(p)/p^{1 + i\tau}$ is bounded by
$(1 - K\lambda) \log(1/\alpha) + (2 + 2K) \log \log(|\tau| + 3) + 7.28 +
(K - K\lambda)(M + M'(e^{1/\alpha}))$.

The real part of $g(p)/p^{1 + i\tau}$ is $g(p) \cos(\tau \log p)/p$. Since
$\log \log e^{1/\alpha} = \log(1/\alpha)$, the Meissel–Mertens constant cancels, and the
defining equation for $\lambda$ turns the right side into
$(1 - K) \log(1/\alpha) + (2 + 2K) \log \log(|\tau| + 3) + 7.28 +
K \sum_{p \le e^{1/\alpha}} g(p)/p$.
The claim then follows from $g(p)(\cos(\tau \log p) - K) \le |\cos(\tau \log p) - K|$ and the
cosine-weighted bound `MetaMathlibExt.sum_abs_cos_sub_div_primes_le`.

## Main results

* `MetaMathlibExt.re_sum_div_primes_cpow_le`

## References

* Matteo Bordignon and Forrest J. Francis, *Explicit Improvements to the Burgess Bound via
  Pólya--Vinogradov*, INTEGERS 24 (2024), Article A66.
-/

open Real

namespace MetaMathlibExt

/-- For a positive natural base `p > 0`, the real part of `a / p ^ (1 + τ i)` is
`a cos (τ log p) / p`. -/
private lemma re_div_cpow_one_add_mul_I (a : ℝ) {p : ℕ} (hp : 0 < p) (τ : ℝ) :
    ((a : ℂ) / (p : ℂ) ^ (1 + τ * Complex.I)).re = a * cos (τ * log p) / p := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Complex.cpow_add _ _ hp', Complex.cpow_one, Complex.cpow_def_of_ne_zero hp',
    show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log hpr.le,
    show (Real.log p : ℂ) * (τ * Complex.I) = ((Real.log p * τ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  have key : (a : ℂ) / (((p : ℝ) : ℂ) * Complex.exp (((Real.log p * τ : ℝ) : ℂ) * Complex.I)) =
      ((a / p : ℝ) : ℂ) * Complex.exp (((-(Real.log p * τ) : ℝ) : ℂ) * Complex.I) := by
    rw [show (((-(Real.log p * τ) : ℝ) : ℂ) * Complex.I) =
      -(((Real.log p * τ : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg]
    have hp'' : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpr.ne'
    push_cast
    field_simp
  rw [key, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    mul_comm (Real.log p) τ]
  ring

/-- The reduction to the cosine-weighted bound, over any finite set of primes `s` and for any
real numbers `L`, `C` and `M`. -/
private theorem re_sum_le_of_sum_abs_cos_le {K : ℝ} {g : ℕ → ℝ}
    (hg : ∀ p, p.Prime → |g p| ≤ 1) {lam M : ℝ} (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hlam : ∑ p ∈ s, (1 - g p) / p = lam * ∑ p ∈ s, (1 : ℝ) / p) (τ L C : ℝ)
    (hcos : ∑ p ∈ s, |cos (τ * log p) - K| / p ≤ (1 - K) * L + C) :
    (∑ p ∈ s, (g p : ℂ) / (p : ℂ) ^ (1 + τ * Complex.I)).re ≤
      (1 - K * lam) * L + C + (K - K * lam) * (M + ((∑ p ∈ s, (1 : ℝ) / p) - L - M)) := by
  rw [Complex.re_sum]
  have hre : ∀ p ∈ s, ((g p : ℂ) / (p : ℂ) ^ (1 + τ * Complex.I)).re =
      g p * cos (τ * log p) / p := fun p hp => re_div_cpow_one_add_mul_I _ (hs p hp).pos τ
  rw [Finset.sum_congr rfl hre]
  have hterm : ∀ p ∈ s, g p * cos (τ * log p) / p - K * (g p / p) ≤
      |cos (τ * log p) - K| / p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hs p hp).pos
    rw [← mul_div_assoc, ← sub_div]
    gcongr
    calc g p * cos (τ * log p) - K * g p = g p * (cos (τ * log p) - K) := by ring
      _ ≤ |g p * (cos (τ * log p) - K)| := le_abs_self _
      _ = |g p| * |cos (τ * log p) - K| := abs_mul _ _
      _ ≤ 1 * |cos (τ * log p) - K| := by gcongr; exact hg p (hs p hp)
      _ = |cos (τ * log p) - K| := one_mul _
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have h1 : ∑ p ∈ s, (1 - g p) / p = ∑ p ∈ s, (1 : ℝ) / p - ∑ p ∈ s, g p / p := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => sub_div _ _ _
  have h2 : K * (lam * ∑ p ∈ s, (1 : ℝ) / p) =
      K * (∑ p ∈ s, (1 : ℝ) / p - ∑ p ∈ s, g p / p) := by rw [← hlam, h1]
  nlinarith [hsum, hcos, h2]

/-- **Upper bound for twisted prime sums with real coefficients.** Throughout, sums over $p$ run
over primes. Let $K$ be a real number with
$\frac{1}{2\pi} \int_0^{2\pi} |\cos t - K| \, dt = 1 - K$. Let $g$ be a real-valued function on
the natural numbers with $|g(p)| \le 1$ for every prime $p$, let $\alpha$ be a real number with
$0 < \alpha \le 1$, put $x = e^{1/\alpha}$, and let $\lambda$ be a real number with
$\sum_{p \le x} (1 - g(p))/p = \lambda \sum_{p \le x} 1/p$. Let $M$ be the Meissel–Mertens
constant and $M'(x) = \sum_{p \le x} 1/p - \log \log x - M$. Then for every real $\tau$,
$\operatorname{Re} \sum_{p \le x} g(p)/p^{1 + i\tau}$ is at most
$(1 - K\lambda) \log(1/\alpha) + (2 + 2K) \log \log(|\tau| + 3) + 7.28 +
(K - K\lambda)(M + M'(x))$.

The paper prints $(2 + 2K)(\log \log |\tau| + 3)$; its proof applies Lemma 7, which has
$\log \log(|\tau| + 3)$, and the printed form fails at $\alpha = 1$, $g \equiv 1$,
$\tau = 1.0001$. The paper allows $\alpha \in [0, 1]$; here $\alpha > 0$, where $e^{1/\alpha}$
is defined.

Source: Matteo Bordignon and Forrest J. Francis, *Explicit Improvements to the Burgess Bound via
Pólya--Vinogradov*, INTEGERS 24 (2024), Article A66, Lemma 8 (`integers-2024-A66-lem-8`). -/
public theorem re_sum_div_primes_cpow_le {K : ℝ}
    (hK : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - K| = 1 - K)
    {g : ℕ → ℝ} (hg : ∀ p, p.Prime → |g p| ≤ 1) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {lam : ℝ}
    (hlam : ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, (1 - g p) / p =
      lam * ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, (1 : ℝ) / p) (τ : ℝ) :
    (∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime,
        (g p : ℂ) / (p : ℂ) ^ (1 + τ * Complex.I)).re ≤
      (1 - K * lam) * log (1 / α) + (2 + 2 * K) * log (log (|τ| + 3)) + 7.28 +
        (K - K * lam) * (meisselMertensConstant +
          ((∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
            log (log (exp (1 / α))) - meisselMertensConstant)) := by
  rw [log_exp, add_assoc ((1 - K * lam) * log (1 / α))]
  exact re_sum_le_of_sum_abs_cos_le hg _ (fun p hp => (Finset.mem_filter.mp hp).2) hlam τ _ _
    (by rw [← add_assoc]; exact sum_abs_cos_sub_div_primes_le hK hα₀ hα₁ τ)

end MetaMathlibExt
