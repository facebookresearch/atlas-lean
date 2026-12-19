/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HyperharmonicEulerSums
import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
import MathlibExt.NumberTheory.HyperharmonicEulerSumsHyperharmonicEulerSumHalfHalfMemPiMul
import Mathlib.Tactic.LinearCombination

/-!
# Binomially weighted odd harmonic sums at half-integers

For a binomial weight of degree less than the exponent, the sum is a multiple of $\pi$
by an element of the Euler sum period algebra.
-/

namespace MetaMathlibExt

open scoped Real

noncomputable section

namespace OddHarmonicHalfShiftPeriods

private def term (k p : ℕ) (d : ℤ) (n : ℕ) :=
  generalizedHyperharmonic n k (1 / 2) / ((n : ℂ) + (d + 1 / 2)) ^ p

-- Multiplication by n - m lowers the exponent in one term and leaves the other unchanged.
private lemma weighted (k p m : ℕ) (hm : m < p) (d : ℤ) :
    ∃ x ∈ eulerSumPeriodAlgebra, HasSum (fun n => (n.choose m : ℂ) * term k p d n) (π * x) := by
  induction m generalizing p with
  | zero =>
    have h := hyperharmonicEulerSum_half_half_mem_pi_mul k 0 d p (by omega)
    simp only [hyperharmonicEulerSum_eq_tsum, Int.cast_zero, zero_add, zpow_natCast] at h
    obtain ⟨hs, x, hx, he⟩ := h
    refine ⟨x, hx, ?_⟩
    rw [← he]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, term]
    exact ((summable_nat_add_iff k).mp hs).hasSum
  | succ m ih =>
    obtain _ | p := p
    · omega
    obtain ⟨x, hx, hs⟩ := ih p (by omega)
    obtain ⟨y, hy, ht⟩ := ih (p + 1) (by omega)
    let a : ℂ := m + (d + 1 / 2)
    let b : ℂ := ((m : ℂ) + 1)⁻¹
    have ha : a ∈ eulerSumPeriodAlgebra := by
      simpa [a] using eulerSumPeriodAlgebra.algebraMap_mem ((m : ℚ) + (d + 1 / 2))
    have hb : b ∈ eulerSumPeriodAlgebra := by
      simpa [b] using eulerSumPeriodAlgebra.algebraMap_mem (((m : ℚ) + 1)⁻¹)
    refine ⟨b * (x - a * y), mul_mem hb (sub_mem hx (mul_mem ha hy)), ?_⟩
    rw [mul_left_comm (π : ℂ) b, mul_sub, mul_left_comm (π : ℂ) a]
    refine ((hs.sub (ht.mul_left a)).mul_left b).congr_fun fun n => ?_
    have hc : (n.choose (m + 1) : ℂ) * (m + 1) = n.choose m * ((n : ℂ) - m) := by
      by_cases hmn : m ≤ n
      · exact_mod_cast (by rw [Nat.choose_succ_right_eq, Nat.cast_mul, Nat.cast_sub hmn] :
          ((n.choose (m + 1) * (m + 1) : ℕ) : ℂ) = n.choose m * ((n : ℂ) - m))
      · simp [Nat.choose_eq_zero_of_lt (show n < m by omega),
          Nat.choose_eq_zero_of_lt (show n < m + 1 by omega)]
    have he : term k p d n = ((n : ℂ) + (d + 1 / 2)) * term k (p + 1) d n := by
      have hn : (n : ℂ) + (d + 1 / 2) ≠ 0 := by
        intro h
        have e : (2 : ℂ) * (n + (d : ℂ)) + 1 = 0 := by linear_combination 2 * h
        have : (2 : ℤ) * (n + d) + 1 = 0 := by exact_mod_cast e
        omega
      rw [term, term, pow_succ, ← div_div, mul_div_cancel₀ _ hn]
    dsimp only [a, b]
    rw [he, ← div_eq_inv_mul, eq_div_iff (by norm_cast : (m : ℂ) + 1 ≠ 0)]
    linear_combination term k (p + 1) d n * hc

end OddHarmonicHalfShiftPeriods

open OddHarmonicHalfShiftPeriods in
/-- **Odd harmonic central binomial sums with weight $\binom{n}{m}$ at half-integer shifts.**
Let $k, m \ge 0$ and $p > m$ be integers, let $a = d + 1/2$ with $d$ an integer, and let $O_n(k)$
denote the depth-$k$ odd harmonic number. Then the series of real numbers
$$\sum_{n \ge 0} \binom{n}{m} \frac{\binom{2n}{n} O_n(k)}{4^n (n + a)^p}$$
converges, and its sum equals $\pi x$ for some $x$ in the algebra
$\mathbb{Q}[\log 2, \pi^2, \zeta(3), \zeta(5), \dots] \subseteq \mathbb{C}$. The terms with $n < k$
are $0$, since $O_n(k) = 0$ for $n < k$, so this is also the sum over $n \ge k$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 7, second part (`integers-2026-A81-cor-7`). -/
public theorem choose_centralBinom_oddMultipleHarmonic_half_sum_mem_pi_mul
    (k p m : ℕ) (hmp : m < p) (d : ℤ) :
    Summable (fun n : ℕ => (n.choose m : ℝ) * ((2 * n).choose n : ℝ) *
        oddMultipleHarmonic k n / (4 ^ n * ((n : ℝ) + (d + 1 / 2)) ^ p)) ∧
      ∃ x ∈ eulerSumPeriodAlgebra,
        ((∑' n : ℕ, (n.choose m : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n : ℝ) + (d + 1 / 2)) ^ p) : ℝ) : ℂ) = π * x := by
  let f (n : ℕ) := (n.choose m : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
    (4 ^ n * ((n : ℝ) + (d + 1 / 2)) ^ p)
  obtain ⟨x, hx, hs⟩ := weighted k p m hmp d
  have h : HasSum (fun n => (f n : ℂ)) (π * x) := by
    refine hs.congr_fun fun n => ?_
    rw [term, generalizedHyperharmonic_half_eq]
    unfold f
    push_cast
    ring
  exact ⟨Complex.summable_ofReal.mp h.summable, x, hx, (Complex.ofReal_tsum f).trans h.tsum_eq⟩

end

end MetaMathlibExt
