/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The VSTAT oracle and the statistical dimension with average correlation

For a distribution `D` on a type `X` and `t > 0`, the oracle `VSTAT(t)` may answer a measurable
query `h : X → [0, 1]` with any value `v` such that `|v - p| ≤ max (1/t) √(p (1 - p) / t)`, where
`p = ∫ h ∂D` (`vstatAnswers`). Consider the distributions `D'` that are absolutely continuous with
respect to `D` and whose density `dD'/dD` has `dD'/dD - 1 ∈ L²(D)` (`L2DensityDistribution`). For
two of them, the pairwise correlation is `∫ (dD₁/dD - 1) (dD₂/dD - 1) ∂D` (`pairwiseCorrelation`),
and for a nonempty finite family of them, the average correlation is the mean of the absolute
pairwise correlations over its ordered pairs (`averageCorrelation`). The statistical dimension of
a nonempty finite family `ℋ` of them with average correlation `γ` is the largest `d` such that
every subfamily of `ℋ` with at least `|ℋ|/d` members has average correlation at most `γ`
(`statisticalDimension`). The statistical dimension of the problem of distinguishing `D` from a
family `𝒟` is the largest `d` for which some nonempty finite family `ℋ ⊆ 𝒟` of them has dimension
at least `d` (`decisionStatisticalDimension`).

## Implementation notes

A distribution is a probability measure (`MeasureTheory.ProbabilityMeasure`), a query is a
measurable function with values in `[0, 1]`, and `t` is a positive real number, all built into the
types. With these, `p` is the genuine expectation, `p (1 - p) ≥ 0` and `1/t` is defined, so no
value of `vstatAnswers` depends on a convention. The density `dD'/dD` is Mathlib's Radon–Nikodym
derivative `MeasureTheory.Measure.rnDeriv`, read in `ℝ`; for an absolutely continuous `D'` it is
the genuine density, and the square integrability makes the correlations finite integrals.

A family is a `Finset`, and the families whose average correlation is taken are nonempty, so the
average divides by a positive number. In the statistical dimension, `d` is a positive natural
number, so `|ℋ|/d` is a genuine quotient, positive for nonempty `ℋ`, and the subfamilies with at
least `|ℋ|/d` members are nonempty. A largest admissible `d` exists only among natural numbers: the
admissible real `d` form an open interval. The dimensions are valued in `ℕ∞ = ℕ ∪ {∞}`, as the
supremum of the admissible `d`, which is the largest admissible `d` when there is one, `∞` when
every positive `d` is admissible, and `0` when no positive `d` is.

## Main definitions

* `MathlibExt.Probability.LearningTheory.StatisticalQuery.vstatAnswers`.
* `MathlibExt.Probability.LearningTheory.StatisticalQuery.L2DensityDistribution`.
* `MathlibExt.Probability.LearningTheory.StatisticalQuery.pairwiseCorrelation`.
* `MathlibExt.Probability.LearningTheory.StatisticalQuery.averageCorrelation`.
* `MathlibExt.Probability.LearningTheory.StatisticalQuery.statisticalDimension`.
* `MathlibExt.Probability.LearningTheory.StatisticalQuery.decisionStatisticalDimension`.

## References

* [V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala and Y. Xiao, *Statistical algorithms and a
  lower bound for detecting planted cliques* (not read; unverified)][feldman2017statistical]
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Probability.LearningTheory.StatisticalQuery

variable {X : Type*} [MeasurableSpace X]

/-- **Answers of the VSTAT oracle.** Let $D$ be a probability measure on a measurable space
$\mathcal{X}$, let $t > 0$ be a real number, and let $h : \mathcal{X} \to [0, 1]$ be a measurable
query, with $p = \int h \, dD$. The oracle $\mathrm{VSTAT}(t)$ may answer $h$ with any
$v \in \mathbb{R}$ such that $|v - p| \le \max\{1/t, \sqrt{p(1 - p)/t}\}$; this is the set of
these $v$.

Source: [V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala and Y. Xiao, *Statistical algorithms
and a lower bound for detecting planted cliques* (not read; unverified)][feldman2017statistical]. -/
noncomputable def vstatAnswers (D : ProbabilityMeasure X) (t : Set.Ioi (0 : ℝ))
    (h : {h : X → ℝ // Measurable h ∧ ∀ x, h x ∈ Set.Icc (0 : ℝ) 1}) : Set ℝ :=
  {v | |v - ∫ x, h.1 x ∂(D : Measure X)| ≤ max (1 / (t : ℝ))
    (Real.sqrt ((∫ x, h.1 x ∂(D : Measure X)) * (1 - ∫ x, h.1 x ∂(D : Measure X)) / (t : ℝ)))}

/-- **Distribution with a square-integrable density.** Let $D$ be a probability measure on a
measurable space $\mathcal{X}$. This is the type of probability measures $D'$ on $\mathcal{X}$ that
are absolutely continuous with respect to $D$, so that the density $\tfrac{dD'}{dD}$ (the
Radon–Nikodym derivative, read in $\mathbb{R}$) exists, and that have
$\tfrac{dD'}{dD} - 1 \in L^2(D)$.

Source: [V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala and Y. Xiao, *Statistical algorithms
and a lower bound for detecting planted cliques* (not read; unverified)][feldman2017statistical]. -/
abbrev L2DensityDistribution (D : ProbabilityMeasure X) : Type _ :=
  {D' : ProbabilityMeasure X // (D' : Measure X) ≪ (D : Measure X) ∧
    MemLp (fun x => ((D' : Measure X).rnDeriv (D : Measure X) x).toReal - 1) 2 (D : Measure X)}

/-- **Pairwise correlation relative to a reference distribution.** Let $D$ be a probability
measure on a measurable space $\mathcal{X}$, and let $D_1$ and $D_2$ be probability measures on
$\mathcal{X}$ that are absolutely continuous with respect to $D$ and whose densities
$\tfrac{dD_i}{dD}$ (Radon–Nikodym derivatives, read in $\mathbb{R}$) have
$\tfrac{dD_i}{dD} - 1 \in L^2(D)$. The pairwise correlation of $D_1$ and $D_2$ relative to $D$ is
the finite number
$\chi_D(D_1, D_2) = \int (\tfrac{dD_1}{dD} - 1)(\tfrac{dD_2}{dD} - 1) \, dD$.

Source: [V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala and Y. Xiao, *Statistical algorithms
and a lower bound for detecting planted cliques* (not read; unverified)][feldman2017statistical]. -/
noncomputable def pairwiseCorrelation (D : ProbabilityMeasure X)
    (D₁ D₂ : L2DensityDistribution D) : ℝ :=
  ∫ x, (((D₁.1 : Measure X).rnDeriv (D : Measure X) x).toReal - 1) *
    (((D₂.1 : Measure X).rnDeriv (D : Measure X) x).toReal - 1) ∂(D : Measure X)

/-- **Average pairwise correlation of a finite family.** Let $D$ be a probability measure on a
measurable space $\mathcal{X}$, and let $\mathcal{H}'$ be a nonempty finite set, with
$|\mathcal{H}'|$ members, of probability measures on $\mathcal{X}$ that are absolutely continuous
with respect to $D$ and whose densities $\tfrac{dD_i}{dD}$ (Radon–Nikodym derivatives, read in
$\mathbb{R}$) have $\tfrac{dD_i}{dD} - 1 \in L^2(D)$. For two of them let
$\chi_D(D_1, D_2) = \int (\tfrac{dD_1}{dD} - 1)(\tfrac{dD_2}{dD} - 1) \, dD$ be their pairwise
correlation relative to $D$. The average pairwise correlation of $\mathcal{H}'$ relative to $D$ is
$\rho(\mathcal{H}', D) = \frac{1}{|\mathcal{H}'|^2} \sum_{D_1, D_2 \in \mathcal{H}'}
|\chi_D(D_1, D_2)|$, the sum running over ordered pairs.

Source: [V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala and Y. Xiao, *Statistical algorithms
and a lower bound for detecting planted cliques* (not read; unverified)][feldman2017statistical]. -/
noncomputable def averageCorrelation (D : ProbabilityMeasure X)
    (ℋ' : {s : Finset (L2DensityDistribution D) // s.Nonempty}) : ℝ :=
  1 / (ℋ'.1.card : ℝ) ^ 2 * ∑ D₁ ∈ ℋ'.1, ∑ D₂ ∈ ℋ'.1, |pairwiseCorrelation D D₁ D₂|

/-- **Statistical dimension with average correlation.** Let $D$ be a probability measure on a
measurable space $\mathcal{X}$, let $\gamma \in \mathbb{R}$, and let $\mathcal{H}$ be a nonempty
finite set, with $|\mathcal{H}|$ members, of probability measures on $\mathcal{X}$ that are
absolutely continuous with respect to $D$ and whose densities $\tfrac{dD_i}{dD}$ (Radon–Nikodym
derivatives, read in $\mathbb{R}$) have $\tfrac{dD_i}{dD} - 1 \in L^2(D)$. For a nonempty
$\mathcal{H}' \subseteq \mathcal{H}$ let
$\rho(\mathcal{H}', D) = \frac{1}{|\mathcal{H}'|^2} \sum_{D_1, D_2 \in \mathcal{H}'}
|\chi_D(D_1, D_2)|$ be its average pairwise correlation relative to $D$, where
$\chi_D(D_1, D_2) = \int (\tfrac{dD_1}{dD} - 1)(\tfrac{dD_2}{dD} - 1) \, dD$. The statistical
dimension $\mathrm{SDA}(\mathcal{H}, D, \gamma)$ of $\mathcal{H}$ relative to $D$ with average
correlation $\gamma$ is the largest positive natural number $d$ such that every
$\mathcal{H}' \subseteq \mathcal{H}$ with $|\mathcal{H}'| \ge |\mathcal{H}|/d$ has
$\rho(\mathcal{H}', D) \le \gamma$; such an $\mathcal{H}'$ is nonempty, as $|\mathcal{H}|/d > 0$.
A largest admissible $d$ exists only among natural numbers, since the admissible real numbers $d$
form an open interval. The dimension is valued in $\mathbb{N} \cup \{\infty\}$, as the supremum of
the admissible $d$: it is the largest admissible $d$ when there is one, $\infty$ when every
positive $d$ is admissible, and $0$ when no positive $d$ is admissible, which happens exactly
when $\rho(\mathcal{H}, D) > \gamma$.

Source: [V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala and Y. Xiao, *Statistical algorithms
and a lower bound for detecting planted cliques* (not read; unverified)][feldman2017statistical]. -/
noncomputable def statisticalDimension (D : ProbabilityMeasure X)
    (ℋ : {s : Finset (L2DensityDistribution D) // s.Nonempty}) (γ : ℝ) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : 0 < d ∧ ∀ ℋ' : {s : Finset (L2DensityDistribution D) // s.Nonempty},
      ℋ'.1 ⊆ ℋ.1 → (ℋ.1.card : ℝ) / d ≤ ℋ'.1.card → averageCorrelation D ℋ' ≤ γ), (d : ℕ∞)

/-- **Statistical dimension of a decision problem.** Let $D$ be a probability measure on a
measurable space $\mathcal{X}$, let $\mathcal{D}$ be a set of probability measures on
$\mathcal{X}$, and let $\gamma \in \mathbb{R}$. The decision problem $B(\mathcal{D}, D)$ is to
distinguish $D$ from the family $\mathcal{D}$. A witness family is a nonempty finite set
$\mathcal{H} \subseteq \mathcal{D}$ of probability measures that are absolutely continuous with
respect to $D$ and whose densities $\tfrac{dD_i}{dD}$ (Radon–Nikodym derivatives, read in
$\mathbb{R}$) have $\tfrac{dD_i}{dD} - 1 \in L^2(D)$. For such an $\mathcal{H}$, with
$|\mathcal{H}|$ members, and a nonempty $\mathcal{H}' \subseteq \mathcal{H}$, let
$\rho(\mathcal{H}', D) = \frac{1}{|\mathcal{H}'|^2} \sum_{D_1, D_2 \in \mathcal{H}'}
|\chi_D(D_1, D_2)|$, where
$\chi_D(D_1, D_2) = \int (\tfrac{dD_1}{dD} - 1)(\tfrac{dD_2}{dD} - 1) \, dD$. Call a positive
natural number $d$ admissible when every $\mathcal{H}' \subseteq \mathcal{H}$ with
$|\mathcal{H}'| \ge |\mathcal{H}|/d$ has $\rho(\mathcal{H}', D) \le \gamma$, and let
$\mathrm{SDA}(\mathcal{H}, D, \gamma) \in \mathbb{N} \cup \{\infty\}$ be the largest admissible
$d$: it is $\infty$ when every positive $d$ is admissible, and $0$ when no positive $d$ is
admissible, which happens exactly when $\rho(\mathcal{H}, D) > \gamma$. The statistical
dimension $\mathrm{SDA}(B(\mathcal{D}, D), \gamma)$ is the largest natural number $d$ for which
some witness family $\mathcal{H}$ has $\mathrm{SDA}(\mathcal{H}, D, \gamma) \ge d$. It is valued in
$\mathbb{N} \cup \{\infty\}$, as the supremum of these $d$, which is $\infty$ when they are
unbounded and $0$ when there is no witness family.

Source: [V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala and Y. Xiao, *Statistical algorithms
and a lower bound for detecting planted cliques* (not read; unverified)][feldman2017statistical]. -/
noncomputable def decisionStatisticalDimension (𝒟 : Set (ProbabilityMeasure X))
    (D : ProbabilityMeasure X) (γ : ℝ) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : ∃ ℋ : {s : Finset (L2DensityDistribution D) // s.Nonempty},
      (∀ D' ∈ ℋ.1, D'.1 ∈ 𝒟) ∧ (d : ℕ∞) ≤ statisticalDimension D ℋ γ), (d : ℕ∞)

end MathlibExt.Probability.LearningTheory.StatisticalQuery
