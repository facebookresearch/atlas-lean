/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
public import MathlibExt.NumberTheory.CentralBinomialBetaPartialFractions
public import MathlibExt.NumberTheory.HyperharmonicEulerCentralBinomial
public import MathlibExt.NumberTheory.HyperharmonicEulerSums
public import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum
import MathlibExt.NumberTheory.HyperharmonicEulerSums.BetaPeriods

/-!
# Odd harmonic central binomial sums at three quarters

* `MetaMathlibExt.choose_centralBinom_oddMultipleHarmonic_three_quarter_sum_mem`
-/

namespace MetaMathlibExt

@[expose] public section

open Real

section Helpers

private noncomputable def quarterTerm (k p m n : ℕ) : ℝ :=
  (n.choose m : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
    (4 ^ n * ((n : ℝ) + 3 / 4) ^ p)

private lemma quarterTerm_step (k p m n : ℕ) :
    quarterTerm k (p + 1) (m + 1) n =
      (quarterTerm k p m n - (m + 3 / 4 : ℝ) * quarterTerm k (p + 1) m n) /
        (m + 1 : ℝ) := by
  have hc : (n.choose (m + 1) : ℝ) * (m + 1 : ℝ) = n.choose m * ((n : ℝ) - m) := by
    by_cases h : m ≤ n
    · have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n m)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using he
    · simp [Nat.choose_eq_zero_of_lt (show n < m by omega),
        Nat.choose_eq_zero_of_lt (show n < m + 1 by omega)]
  unfold quarterTerm
  rw [pow_succ]
  field_simp
  linear_combination 4 * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n * hc

private noncomputable def quarterScale : ℂ :=
  ((π / (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹) : ℝ) : ℂ)

private def isQuarterPeriod (z : ℂ) : Prop :=
  ∃ x ∈ eulerSumBetaPeriodAlgebra, z = quarterScale * x

private lemma period_step (m : ℕ) (x y : ℂ) (hx : isQuarterPeriod x)
    (hy : isQuarterPeriod y) :
    isQuarterPeriod ((x - (m + 3 / 4 : ℂ) * y) / (m + 1 : ℂ)) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have hq (q : ℚ) : (q : ℂ) ∈ eulerSumBetaPeriodAlgebra :=
    eulerSumBetaPeriodAlgebra.algebraMap_mem q
  refine ⟨(a - (m + 3 / 4 : ℂ) * b) * (m + 1 : ℂ)⁻¹, ?_, by ring⟩
  refine mul_mem (sub_mem ha (mul_mem ?_ hb)) ?_
  · simpa using hq (m + 3 / 4)
  · simpa using hq (m + 1)⁻¹

private lemma unweighted_hasSum (k p : ℕ) :
    ∃ z : ℂ, HasSum (fun n => (quarterTerm k (p + 1) 0 n : ℂ)) z ∧ isQuarterPeriod z := by
  obtain ⟨x, hx, h⟩ := exists_hasSum_generalizedHyperharmonic_eq_beta_mul
    eulerSumBetaPeriodAlgebra (a := 3 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun n _ hz => polygamma_quarters_mem_eulerSumBetaPeriodAlgebra n
      (by norm_num at hz ⊢; tauto)) k p
  rw [beta_quarters_eq_lemniscate.2, Complex.ofReal_mul, mul_comm (Complex.ofReal 2),
    mul_assoc] at h
  refine ⟨_, h.congr_fun fun n => ?_, _, mul_mem (by simp) hx, rfl⟩
  rw [show (1 - ((1 / 2 : ℝ) : ℂ)) = 1 / 2 by norm_num, generalizedHyperharmonic_half_eq]
  simp only [quarterTerm, Nat.choose_zero_right, Nat.cast_one, one_mul]
  push_cast
  rw [← div_div, div_mul_eq_mul_div]

private lemma weighted_hasSum (k p m : ℕ) (hmp : m < p) :
    ∃ z : ℂ, HasSum (fun n => (quarterTerm k p m n : ℂ)) z ∧ isQuarterPeriod z := by
  induction m generalizing p with
  | zero =>
    obtain _ | p := p
    · omega
    exact unweighted_hasSum k p
  | succ m ih =>
    obtain _ | p := p
    · omega
    obtain ⟨x, hx, hPx⟩ := ih p (by omega)
    obtain ⟨y, hy, hPy⟩ := ih (p + 1) (by omega)
    refine ⟨_, ?_, period_step m x y hPx hPy⟩
    refine ((hx.sub (hy.mul_left (m + 3 / 4 : ℂ))).div_const (m + 1 : ℂ)).congr_fun fun n => ?_
    rw [quarterTerm_step]
    push_cast
    rfl

end Helpers

/-- **Odd harmonic central binomial sums with weight $\binom{n}{m}$ at shift $3/4$.** Let
$k, m \ge 0$ and $p > m$ be integers, let $O_n(k)$ denote the depth-$k$ odd harmonic number, let
$\beta$ be the Dirichlet beta function, and let
$$\varpi = 2 \int_0^1 \frac{dt}{\sqrt{1 - t^4}}$$
be the lemniscate constant. Then the series of real numbers
$$\sum_{n \ge 0} \binom{n}{m} \frac{\binom{2n}{n} O_n(k)}{4^n (n + 3/4)^p}$$
converges, and its sum equals $(\pi / \varpi) x$ for some $x$ in the algebra
$\mathbb{Q}[\log 2, \pi, \zeta(2j+1)_{j \ge 1}, \beta(2j)_{j \ge 1}] \subseteq \mathbb{C}$. The
terms with $n < k$ are $0$, since $O_n(k) = 0$ for $n < k$, so this is also the sum over $n \ge k$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 10, second statement (`integers-2026-A81-cor-10`). -/
public theorem choose_centralBinom_oddMultipleHarmonic_three_quarter_sum_mem
    (k p m : ℕ) (hmp : m < p) :
    Summable (fun n : ℕ => (n.choose m : ℝ) * ((2 * n).choose n : ℝ) *
        oddMultipleHarmonic k n / (4 ^ n * ((n : ℝ) + 3 / 4) ^ p)) ∧
      ∃ x ∈ eulerSumBetaPeriodAlgebra,
        ((∑' n : ℕ, (n.choose m : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n : ℝ) + 3 / 4) ^ p) : ℝ) : ℂ) =
          ((π / (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹) : ℝ) : ℂ) * x
    := by
  obtain ⟨z, hs, hz⟩ := weighted_hasSum k p m hmp
  refine ⟨Complex.summable_ofReal.mp hs.summable, ?_⟩
  change isQuarterPeriod ((∑' n, quarterTerm k p m n : ℝ) : ℂ)
  rw [Complex.ofReal_tsum, hs.tsum_eq]
  exact hz

end

end MetaMathlibExt
