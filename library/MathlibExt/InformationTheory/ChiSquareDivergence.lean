/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FDivergence
public import MathlibExt.InformationTheory.CountableRenyiDivergence
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Topology.EMetricSpace.Weak

/-!
# Pearson chi-square divergence

For functions `p q : X → ℝ≥0∞`, the Pearson chi-square divergence `chiSquareDiv p q` is the sum
`∑' x, edist (p x) (q x) ^ 2 / q x` in `ℝ≥0∞`, the discrete form of
`χ²(P ‖ Q) = ∫ (dP - dQ)² / dQ` (Polyanskiy–Wu, *Information Theory: From Coding to Learning*,
(7.4)). A point where `q` vanishes and `p` does not contributes `∞`.

## Main results

* `chiSquareDiv_eq_top_of_not_support_subset`: the divergence is `∞` when the support of `p` is
  not contained in that of `q`.
* `chiSquareDiv_eq_tsum_sub_one`: for probability mass functions, it is `∑' x, p x ^ 2 / q x - 1`.
* `chiSquareDiv_eq_fDiv`: on a finite type, for functions with finite values and under support
  inclusion, it is the f-divergence `fDiv` with `f t = (t - 1) ^ 2`.
* `one_add_chiSquareDiv_eq_renyiMoment`, `exp_renyiDiv_two`: for probability mass functions on a
  measurable space with measurable singletons, `1 + χ²` is the Rényi moment of order `2` and the
  exponential of the Rényi divergence of order `2`.

## References

* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*][polyanskiy2024itbook]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExt.InformationTheory.ChiSquareDivergence

open FDivergence RenyiDivergence

variable {X : Type*}

/-- **Pearson chi-square divergence.** For functions $p, q$ from a set $X$ to $[0, \infty]$, the
Pearson $\chi^2$ divergence of $p$ from the reference $q$ is

$$\chi^2(p \,\|\, q) = \sum_{x \in X} \frac{|p(x) - q(x)|^2}{q(x)} \in [0, \infty],$$

a sum of nonnegative terms, read with $0/0 = 0$ and $a/0 = \infty$ for $a > 0$: a point with
$p(x) > 0 = q(x)$ makes the divergence $\infty$. The definition is meant for discrete
probability distributions $p, q$ and accepts any masses; for an infinite mass,
$|\infty - b| = \infty$ for finite $b$, $|\infty - \infty| = 0$, and $a / \infty = 0$ for every
$a$.

Source: introduced here, for the $\chi^2$-divergence of [Y. Polyanskiy and Y. Wu, *Information
Theory: From Coding to Learning* (Definition 7.1, p. 115; (7.4), p. 116)][polyanskiy2024itbook],
which is defined there for probability distributions $P, Q$ as $\int (dP - dQ)^2 / dQ$, the
$f$-divergence with $f(x) = (x - 1)^2$. -/
noncomputable def chiSquareDiv (p q : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, edist (p x) (q x) ^ 2 / q x

-- A term of the sum at a finite point with a finite positive reference mass, as a real number.
private lemma edist_sq_div_eq_ofReal {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (hb0 : b ≠ 0) :
    edist a b ^ 2 / b = ENNReal.ofReal ((a.toReal - b.toReal) ^ 2 / b.toReal) := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have hb0' : b ≠ 0 := by exact_mod_cast hb0
  rw [ENNReal.edist_coe, edist_nndist, ← ENNReal.coe_pow, ← ENNReal.coe_div hb0',
    ← ENNReal.ofReal_coe_nnreal]
  congr 1
  rw [NNReal.coe_div, NNReal.coe_pow, coe_nndist, NNReal.dist_eq, sq_abs]
  simp

/-- **Chi-square divergence off the reference support.** For functions $p, q$ from a set $X$ to
$[0, \infty]$, if some $x$ has $p(x) \ne 0$ and $q(x) = 0$, that is, the support of $p$ is not
contained in that of $q$, then $\chi^2(p \,\|\, q) = \infty$.

Source: derived here from the conventions of [Y. Polyanskiy and Y. Wu, *Information Theory:
From Coding to Learning* (after Definition 7.1, p. 116)][polyanskiy2024itbook] for
$f(x) = (x - 1)^2$. -/
theorem chiSquareDiv_eq_top_of_not_support_subset {p q : X → ℝ≥0∞}
    (h : ¬ Function.support p ⊆ Function.support q) : chiSquareDiv p q = ∞ := by
  obtain ⟨x, hpx, hqx⟩ := Set.not_subset.1 h
  rw [Function.mem_support] at hpx
  rw [Function.notMem_support] at hqx
  have hterm : edist (p x) (q x) ^ 2 / q x = ∞ := by
    rw [hqx, ENNReal.edist_zero_right, ENNReal.div_zero (pow_ne_zero 2 hpx)]
  exact top_unique (hterm ▸ le_tsum (fun x => edist (p x) (q x) ^ 2 / q x) x)

-- For finite masses, under support inclusion, a term of the sum plus twice `p x` is
-- `p x ^ 2 / q x + q x`.
private lemma edist_sq_div_add {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (hab : b = 0 → a = 0) :
    edist a b ^ 2 / b + 2 * a = a ^ 2 / b + b := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [hab rfl]
  rw [edist_sq_div_eq_ofReal ha hb hb0]
  have hbr : 0 < b.toReal := ENNReal.toReal_pos hb0 hb
  have h2 : a ^ 2 / b = ENNReal.ofReal (a.toReal ^ 2 / b.toReal) := by
    rw [ENNReal.ofReal_div_of_pos hbr, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb]
  rw [h2, ← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ENNReal.toReal_ofReal
    ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  rw [show (2 : ℝ≥0∞) * ENNReal.ofReal a.toReal = ENNReal.ofReal (2 * a.toReal) by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
  congr 1
  field_simp
  ring

-- For probability mass functions, `1 + χ²(p ‖ q)` is the sum of `p x ^ 2 / q x`; when the support
-- of `p` is not contained in that of `q`, both sides are `∞`.
theorem one_add_chiSquareDiv (p q : PMF X) :
    1 + chiSquareDiv p q = ∑' x, p x ^ 2 / q x := by
  by_cases hs : Function.support p ⊆ Function.support q
  · have hab (x : X) : q x = 0 → p x = 0 := fun hq => by
      by_contra hp
      exact hs hp hq
    have key : chiSquareDiv p q + 2 = (∑' x, p x ^ 2 / q x) + 1 := by
      have := congrArg (fun f => ∑' x, f x)
        (funext fun x => edist_sq_div_add (p.apply_ne_top x) (q.apply_ne_top x) (hab x))
      simp only at this
      rwa [tsum_add, tsum_add, ENNReal.tsum_mul_left, p.tsum_coe, q.tsum_coe,
        mul_one] at this
    rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ← add_assoc, add_comm (chiSquareDiv p q)] at key
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 key
  · obtain ⟨x, hpx, hqx⟩ := Set.not_subset.1 hs
    rw [Function.mem_support] at hpx
    rw [Function.notMem_support] at hqx
    have hterm : p x ^ 2 / q x = ∞ := by rw [hqx, ENNReal.div_zero (pow_ne_zero 2 hpx)]
    have hsum : ∑' x, p x ^ 2 / q x = ∞ :=
      top_unique (hterm ▸ le_tsum (fun x => p x ^ 2 / q x) x)
    rw [chiSquareDiv_eq_top_of_not_support_subset hs, add_top, hsum]

/-- **Chi-square divergence as a sum of squared masses.** For probability distributions $p, q$
on a set $X$, given by probability mass functions,
$\chi^2(p \,\|\, q) = \sum_{x \in X} p(x)^2 / q(x) - 1$ in $[0, \infty]$, with $0/0 = 0$ and
$a/0 = \infty$ for $a > 0$. When the support of $p$ is not contained in that of $q$, both sides
are $\infty$.

Source: [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* ((7.4),
p. 116)][polyanskiy2024itbook], there as $\int dP^2 / dQ - 1$ for probability distributions;
derived here for probability mass functions. -/
theorem chiSquareDiv_eq_tsum_sub_one (p q : PMF X) :
    chiSquareDiv p q = (∑' x, p x ^ 2 / q x) - 1 :=
  ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top (by rw [add_comm]; exact one_add_chiSquareDiv p q)

/-- **Chi-square divergence as an f-divergence.** For a finite set $X$ and functions
$p, q : X \to [0, \infty)$ such that $p(x) = 0$ wherever $q(x) = 0$,
$\chi^2(p \,\|\, q) = D_f(p \,\|\, q) = \sum_x q(x) f(p(x)/q(x))$ with $f(t) = (t - 1)^2$, the
$f$-divergence on a finite alphabet, in which a point with $q(x) = 0$ contributes $0$.

Source: [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* ((7.4),
p. 116)][polyanskiy2024itbook], for probability distributions; derived here. -/
theorem chiSquareDiv_eq_fDiv [Fintype X] {p q : X → ℝ≥0∞} (hp : ∀ x, p x ≠ ∞)
    (hq : ∀ x, q x ≠ ∞) (hpq : ∀ x, q x = 0 → p x = 0) :
    chiSquareDiv p q = ENNReal.ofReal
      (fDiv (fun t => (t - 1) ^ 2) (fun x => (p x).toReal) (fun x => (q x).toReal)) := by
  rw [chiSquareDiv, tsum_fintype, fDiv, ENNReal.ofReal_sum_of_nonneg fun x _ =>
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases eq_or_ne (q x) 0 with h0 | h0
  · simp [h0, hpq x h0]
  rw [edist_sq_div_eq_ofReal (hp x) (hq x) h0]
  congr 1
  have : (q x).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h0, hq x⟩
  field_simp

/-- **Chi-square divergence and the Rényi moment of order two.** For probability distributions
$p, q$ on a measurable space $X$ with measurable singletons, given by probability mass functions,
$1 + \chi^2(p \,\|\, q) = M_2(p \,\|\, q)$, the Rényi moment of order $2$ of the measures of
$p$ and $q$. Both sides are $\infty$ when the support of $p$ is not contained in that of $q$.

Source: [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (§7.12, after
Definition 7.24, p. 145)][polyanskiy2024itbook], which notes $D_2 = \log(1 + \chi^2)$; derived
here for probability mass functions. -/
theorem one_add_chiSquareDiv_eq_renyiMoment [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) : 1 + chiSquareDiv p q = renyiMoment p.toMeasure q.toMeasure 2 := by
  rw [renyiMoment_toMeasure_eq_tsum p q one_lt_two, one_add_chiSquareDiv]
  refine tsum_congr fun x => ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ← mul_div_assoc, sq]

/-- **Chi-square divergence and the Rényi divergence of order two.** For probability
distributions $p, q$ on a measurable space $X$ with measurable singletons, given by probability
mass functions, $e^{D_2(p \,\|\, q)} = 1 + \chi^2(p \,\|\, q)$, where $D_2$ is the Rényi
divergence of order $2$ of the measures of $p$ and $q$, with the natural logarithm, and
$e^{\infty} = \infty$.

Source: [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (§7.12, after
Definition 7.24, p. 145)][polyanskiy2024itbook], which notes $D_2 = \log(1 + \chi^2)$; derived
here for probability mass functions. -/
theorem exp_renyiDiv_two [MeasurableSpace X] [MeasurableSingletonClass X] (p q : PMF X) :
    EReal.exp (renyiDiv p.toMeasure q.toMeasure 2) = 1 + chiSquareDiv p q := by
  rw [renyiDiv_toMeasure_eq_log_tsum p q one_lt_two, show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num,
    EReal.coe_one, one_mul, ENNReal.exp_log, one_add_chiSquareDiv]
  refine tsum_congr fun x => ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ← mul_div_assoc, sq]

end MathlibExt.InformationTheory.ChiSquareDivergence
