/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.PartialSummation

/-!
# Uniform prime counting in arithmetic progressions

Combine the estimate for logarithmic weights with partial summation.
Use twice the requested exponent for the weighted estimate to cover the
whole interval from the square root of the cutoff upwards.
-/

open Chebyshev Filter Real

namespace MathlibExt.NumberTheory.PrimeCounting.UniformPrimeCountingWanted

/-- **Siegel–Walfisz theorem for primes in arithmetic progressions.** Let $\varphi$ be Euler's
totient function and let $\mathrm{Li}(x) = \int_2^x du / \log u$. For every real $B > 0$ there are
real constants $c > 0$, $C > 0$ and $X_0 \ge 2$ such that for every real $x \ge X_0$ and all
natural numbers $q > 0$ and $b$ with $\gcd(b, q) = 1$ and $q \le (\log x)^B$, the number
$\pi(x; q, b)$ of primes $p \le x$ with $p \equiv b \pmod q$ satisfies
$$\left|\pi(x; q, b) - \frac{\mathrm{Li}(x)}{\varphi(q)}\right| \le C x e^{-c \sqrt{\log x}}.$$

The constants may depend on $B$, but not on $x$, $q$, or $b$. The logarithmic integral is taken
from $2$, as in the source, rather than as the principal value from $0$.

Source: A. Guo, *Exceptional sets for compositions involving Euler's function, the
divisor-sum function and Dedekind's function*, arXiv:2608.19972v1, Lemma
`siegel`, `main.tex` lines 289–295. The official arXiv source file has SHA-256
`b4996cf07cc79703901e7313202c5a795b6e5313745490e0224d3589ff2a2d07`.
-/
public theorem uniform_prime_counting_arithmetic_progression (B : ℝ) (hB : 0 < B) :
    ∃ (c C X₀ : ℝ), 0 < c ∧ 0 < C ∧ 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∀ q b : ℕ, 0 < q → Nat.Coprime b q →
          (q : ℝ) ≤ (Real.log x) ^ B →
            |(((Finset.range (Nat.floor x + 1)).filter fun p =>
                Nat.Prime p ∧ Nat.ModEq q p b).card : ℝ) -
              (∫ u in (2 : ℝ)..x, (Real.log u)⁻¹) / (Nat.totient q : ℝ)| ≤
                C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨a, K, ha, hu, hk, h⟩ := exists_primeClassWeight_error (show 0 < 2 * B by positivity)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 h
  obtain ⟨X, hX⟩ := eventually_atTop.1
    ((eventually_ge_atTop (4 : ℝ)).and ((tendsto_log_atTop.eventually
      (eventually_ge_atTop 4)).and (tendsto_sqrt_atTop.eventually (eventually_ge_atTop Y))))
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine ⟨a / 2, K + 2 / log 2 + ((log 4 + 5) / log 2 ^ 2 + K / log 2 ^ 2),
    max 2 X, by positivity, by positivity, le_max_left _ _, ?_⟩
  intro x hx q b hq hb hmod
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨hx₄, hl, hs⟩ := hX x ((le_max_right _ _).trans hx)
  have hp : 0 < x := by linarith
  have hr := (ZMod.isUnit_iff_coprime b q).mpr hb
  let E := exp (-(a / 2) * √(log x))
  have he : 0 < E := exp_pos _
  rw [← Nat.primeCountingMod_eq_card_filter_range]
  refine (primeCountingMod_error_of_weights b hx₄ (by linarith) (q := q)
    (show 0 ≤ K * E by positivity) ?_).trans ?_
  · intro t ht
    obtain ⟨hm, hd⟩ := compare_cutoffs hB hp hl ht.1 ha
    have ht' : 0 ≤ t := (sqrt_nonneg _).trans ht.1
    exact (hY t (hs.trans ht.1) (hmod.trans hm) _ hr).trans
      ((mul_le_mul_of_nonneg_left hd (mul_nonneg hk.le ht')).trans_eq (by ring))
  · have hv : √x ≤ x * E := sqrt_le_mul_exp hp hl (by linarith)
    have hw : 1 ≤ x * E := le_trans (le_sqrt_of_sq_le (by linarith)) hv
    have h₁ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 / log 2)
    have h₃ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (log 4 + 5) / log 2 ^ 2)
    refine (add_le_add (add_le_add le_rfl (by simpa only [mul_one] using h₁))
      (add_le_add h₃ le_rfl)).trans_eq ?_
    unfold E
    ring

end MathlibExt.NumberTheory.PrimeCounting.UniformPrimeCountingWanted
