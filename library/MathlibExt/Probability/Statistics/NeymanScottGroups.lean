/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Distributions.CochranIndependence
public import MathlibExt.Probability.Statistics.NormalMeanMLE

/-!
# Gaussian groups with incidental means

The Neyman–Scott model has $n \ge 1$ groups of a common size $T \ge 2$. Observation $t$ of
group $i$ is $Y_{it} = \alpha_i + U_{it}$, where the group means $\alpha_i$ are real nuisance
parameters and, for the given means, the errors $U_{it}$ are independent with the common law
$N(0, \sigma^2)$, $\sigma^2 > 0$. This file states the model (`IsGaussianGroupModel`) and two
quantities attached to a group: the within-group sum of squares about the group mean
(`withinSumSq`, built on `ProbabilityTheory.groupMean`) and the Gaussian group likelihood
(`groupLikelihood`), whose closed form is `groupLikelihood_eq`.

## References

* [M. Schumann, T. A. Severini and G. Tripathi, *The role of score and information bias in
  panel data likelihoods* (Example 6.1, p. 1219, and Appendix B.1, (B.1),
  p. 1230)][schumann2023score]
* [R. Koenker, *Incidental Parameters and Dynamic Bias in Panel Data* (p. 1)][koenker2016incidental]
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.NeymanScott

open MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-- **Gaussian groups with incidental means.** In the Neyman–Scott model there are $n \ge 1$
groups of a common size $T \ge 2$. For each group $i$ and each index $t$ the observation
$Y_{it}$ is a real function on a measurable space $\Omega$ with a measure $P$, and

$$Y_{it} = \alpha_i + U_{it}.$$

The means $\alpha_i \in \mathbb{R}$ are fixed, separate nuisance parameters; the model is
stated for given means. The errors $U_{it} = Y_{it} - \alpha_i$ are mutually independent under
$P$ across all groups and observations, and each has the Gaussian law $N(0, \sigma^2)$ under
$P$. The parameter of interest is the common variance $\sigma^2 > 0$.

Groups and observations are numbered from $0$ (`Fin n` and `Fin T`). For values
$y = (Y_{it})$ of the observations, the group mean $\bar Y_i = T^{-1} \sum_t Y_{it}$ is the
mean of the observations labelled $i$ (`groupMean`, with the observations indexed by pairs
$(i, t)$ and labelled by their group), the within-group sum of squares
$Q_i = \sum_t (Y_{it} - \bar Y_i)^2$ is `withinSumSq y i`, and the group likelihood
$L_i(a, v) = (2\pi v)^{-T/2} \exp\bigl(-\frac{1}{2v} \sum_t (Y_{it} - a)^2\bigr)$ at a mean
$a \in \mathbb{R}$ and a variance $v > 0$ is `groupLikelihood (y i) a v`
(`groupLikelihood_eq`).

Source: [M. Schumann, T. A. Severini and G. Tripathi, *The role of score and information bias
in panel data likelihoods* (Example 6.1, p. 1219, and Appendix B.1, (B.1),
p. 1230)][schumann2023score].

Source: [R. Koenker, *Incidental Parameters and Dynamic Bias in Panel Data*
(p. 1)][koenker2016incidental]. -/
structure IsGaussianGroupModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n T : ℕ}
    (α : Fin n → ℝ) (σsq : ℝ≥0) (Y : Fin n → Fin T → Ω → ℝ) : Prop where
  /-- There is at least one group. -/
  one_le_n : 1 ≤ n
  /-- Each group has at least two observations. -/
  two_le_T : 2 ≤ T
  /-- The common variance is positive. -/
  variance_pos : 0 < σsq
  /-- The errors `Y i t - α i` are mutually independent over all pairs `(i, t)`. -/
  iIndepFun_errors : iIndepFun (fun p : Fin n × Fin T => fun ω => Y p.1 p.2 ω - α p.1) P
  /-- Each error `Y i t - α i` has law `N(0, σ²)`. -/
  hasLaw_error : ∀ i t, HasLaw (fun ω => Y i t ω - α i) (gaussianReal 0 σsq) P

/-- **Within-group sum of squares.** Let $y_{it}$ be real observations for groups
$i \in \{0, \dots, n-1\}$ and indices $t \in \{0, \dots, T-1\}$. Index them by the pairs
$(i, t)$, label each by its group $i$, and let $\bar y_i$ be the group mean of the observations
labelled $i$ (`groupMean`), that is $\bar y_i = T^{-1} \sum_t y_{it}$. The within-group sum of
squares of group $i$ is $Q_i = \sum_t (y_{it} - \bar y_i)^2$. For $T = 0$ the group is empty,
its group mean is $0$ by convention, and $Q_i = 0$. -/
noncomputable def withinSumSq {n T : ℕ} (y : Fin n → Fin T → ℝ) (i : Fin n) : ℝ :=
  ∑ t, (y i t - groupMean Prod.fst (fun p : Fin n × Fin T => y p.1 p.2) i) ^ 2

/-- **Gaussian group likelihood.** For real observations $y_0, \dots, y_{T-1}$ of one group, a
candidate mean $a \in \mathbb{R}$ and a variance $v > 0$, the group likelihood $L(a, v)$ is the
likelihood of the iid sample $y$ at the parameter $a$ in the normal location family with
variance $v$, that is the product $\prod_t \varphi_{a, v}(y_t)$ of the $N(a, v)$ densities at
the observations, read as a real number. Its closed form
$(2\pi v)^{-T/2} \exp\bigl(-\frac{1}{2v} \sum_t (y_t - a)^2\bigr)$ is `groupLikelihood_eq`. -/
noncomputable def groupLikelihood {T : ℕ} (y : Fin T → ℝ) (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) : ℝ :=
  ((gaussianMeanFamily v hv).iidLikelihood T a y).toReal

/-- **Closed form of the Gaussian group likelihood.** For real observations
$y_0, \dots, y_{T-1}$, a mean $a \in \mathbb{R}$ and a variance $v > 0$,

$$L(a, v) = (2\pi v)^{-T/2} \exp\Bigl(-\frac{1}{2v} \sum_t (y_t - a)^2\Bigr).$$ -/
theorem groupLikelihood_eq {T : ℕ} (y : Fin T → ℝ) (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    groupLikelihood y a v hv =
      (2 * π * v) ^ (-(T : ℝ) / 2) * Real.exp (-(1 / (2 * v)) * ∑ t, (y t - a) ^ 2) := by
  have hc : (0 : ℝ) ≤ 2 * π * v := by positivity
  simp only [groupLikelihood, NormalizedDensityFamily.iidLikelihood, gaussianMeanFamily,
    ENNReal.toReal_prod, toReal_gaussianPDF, gaussianPDFReal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hc, ← Real.rpow_natCast, ← Real.rpow_mul hc]
    congr 1
    ring
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring

end MathlibExt.Probability.Statistics.NeymanScott
