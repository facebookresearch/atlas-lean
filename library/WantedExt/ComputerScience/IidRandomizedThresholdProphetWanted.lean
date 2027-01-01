/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

/-!
# The i.i.d. prophet inequality with one randomized threshold

Target statement: for `n ≥ 1` independent nonnegative observations with a common law, one
threshold `τ ≥ 0` with randomized tie-breaking at `τ` can be chosen so that no observation is
accepted with probability exactly `1/e`, and then the expected reward is at least `1 - 1/e`
times the expected maximum, in `[0, ∞]`.

## References

* [S. Ehsani, M. Hajiaghayi, T. Kesselheim and S. Singla, *Prophet Secretary for Combinatorial
  Auctions and Matroids*][ehsani2018prophet] (not read; unverified), and its arXiv version
  [arXiv:1710.11213v2][ehsani2018prophetArXiv].
* [J. Correa, P. Foncea, R. Hoeksma, T. Oosterwijk and T. Vredeveld, *Recent Developments in
  Prophet Inequalities*][correa2018recent].
* [J. Correa, P. Foncea, R. Hoeksma, T. Oosterwijk and T. Vredeveld, *Posted Price Mechanisms
  and Optimal Threshold Strategies for Random Arrivals*][correa2021posted].
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- **I.i.d. prophet inequality with one randomized threshold.** Let $X_1, \dots, X_n$, with
$n \ge 1$, be almost surely nonnegative random variables with common law $\mu$, and let
$U_1, \dots, U_n$ be uniform on $[0, 1]$, all $2n$ variables mutually independent. For a
threshold $\tau$ and a probability $p \in [0, 1]$, the rule accepts the first $X_i$ with
$X_i > \tau$, or with $X_i = \tau$ and $U_i < p$ (an independent coin at step $i$ that shows
heads with probability $p$). Its reward is the accepted value, and $0$ if it accepts no value.
There exist $\tau \ge 0$ and $p \in [0, 1]$ such that the rule accepts no value with probability
exactly $e^{-1}$; if $\mu$ has no atoms, then also $\Pr[\max_i X_i \le \tau] = e^{-1}$; and the
expected reward is at least $(1 - e^{-1})\,\mathbb{E}[\max_i X_i]$. Both expectations are
integrals with values in $[0, \infty]$, so when $\mathbb{E}[\max_i X_i] = \infty$ the expected
reward is infinite. The case $n = 1$ is included: the rule then accepts the only value with
probability $1 - e^{-1}$.

Sources:
- [S. Ehsani, M. Hajiaghayi, T. Kesselheim and S. Singla, *Prophet Secretary for Combinatorial
  Auctions and Matroids*, SODA 2018, pp. 700–714][ehsani2018prophet] (not read; unverified),
  read in its arXiv version
  [arXiv:1710.11213v2 (§5.1, Theorem 19 and footnote 4, p. 14)][ehsani2018prophetArXiv], for a
  fixed threshold at which no value is accepted with probability exactly $1/e$ and the bound
  $(1 - 1/e)\,\mathbb{E}[\max_i X_i]$. The source proves it for independent values in uniformly
  random order; its proof picks $\tau$ between $0$ and $\infty$ with
  $\Pr[\max_i X_i \le \tau] = 1/e$, assuming finite means and continuous distribution functions
  without loss of generality, and its footnote 4 says that the continuous approximation corresponds
  to randomized tie-breaking at point masses. The source does not prove the case of infinite mean.
  The coins realized by uniform variables are this statement's choice.
- [J. Correa, P. Foncea, R. Hoeksma, T. Oosterwijk and T. Vredeveld, *Recent Developments in
  Prophet Inequalities*, ACM SIGecom Exchanges 17(1) (§4, p. 66)][correa2018recent], for the
  single threshold with ties broken at random attaining $1 - 1/e$ (credited there to Ehsani et
  al.), the threshold $T$ with $\Pr[\max_i X_i < T] = 1/e$ for continuous distributions, and the
  passage from continuous to general distributions by random tie-breaking; its §5, footnote 3,
  p. 67, proves the bound $1 - 1/e$ for i.i.d. values with continuous distribution function by
  another single-threshold rule: each value independently clears the threshold with
  probability $1/n$, and only the first such value is accepted.
- [J. Correa, P. Foncea, R. Hoeksma, T. Oosterwijk and T. Vredeveld, *Posted Price Mechanisms and
  Optimal Threshold Strategies for Random Arrivals*, Mathematics of Operations Research 46(4)
  (2021) (§1.3, p. 1454)][correa2021posted], for the description of the rule of Ehsani et al. as
  a fixed threshold stopping rule that requires randomized tie-breaking, and for the remark that
  for i.i.d. values the random-order (prophet secretary) problem and the fixed-order problem are
  equivalent. -/
theorem_wanted iid_randomized_threshold_prophet_inequality {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n] (μ : Measure ℝ)
    (X U : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hU : ∀ i, Measurable (U i))
    (hpos : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω) (hind : iIndepFun (Sum.elim X U) P)
    (hlaw : ∀ i, P.map (X i) = μ) (hunif : ∀ i, pdf.IsUniform (U i) (Icc (0 : ℝ) 1) P) :
    ∃ τ p : ℝ, 0 ≤ τ ∧ p ∈ Icc (0 : ℝ) 1 ∧
      P.real {ω | ∀ i, ¬(τ < X i ω ∨ (X i ω = τ ∧ U i ω < p))} = Real.exp (-1) ∧
      (NoAtoms μ → P.real {ω | ∀ i, X i ω ≤ τ} = Real.exp (-1)) ∧
      ENNReal.ofReal (1 - Real.exp (-1)) *
          ∫⁻ ω, ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) ∂P ≤
        ∫⁻ ω, ∑ i, {η | (τ < X i η ∨ (X i η = τ ∧ U i η < p)) ∧
            ∀ j, j < i → ¬(τ < X j η ∨ (X j η = τ ∧ U j η < p))}.indicator
          (fun η ↦ ENNReal.ofReal (X i η)) ω ∂P

end ProbabilityTheory
