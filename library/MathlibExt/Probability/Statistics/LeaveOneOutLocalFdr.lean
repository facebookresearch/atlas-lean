/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.TwoGroupsTesting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Leave-one-out corrected maximum-likelihood estimators of the local false discovery rate

Each feature `j` of a finite set `ι` (a gene, protein or metabolite) is summarized by a statistic
`t j` in a set `X`. In the parametric two-groups model as used by Padilla and Bickel, the
statistic of a null feature has density `g θ₀` and that of an affected feature has density
`g θalt`, where
`g θ`, `θ ∈ Θ`, is a parametric family with known null parameter `θ₀`, and `π₀` is the prior
probability that a feature is null. The local false discovery rate of feature `i` is
`π₀ g θ₀ (t i) / (π₀ g θ₀ (t i) + (1 - π₀) g θalt (t i))`, and an estimate of it plugs estimates
of `θalt` and `π₀` into this formula. Three of the source's maximum-likelihood fits are:

* leave-zero-out (L0O, the plain maximum-likelihood estimate): `(θ, π₀)` maximizes the mixture
  likelihood of all the features over `Θ × [0, 1]`;
* minimum description length (MDL): for each feature `i`, `(θ, π₀)` maximizes the mixture
  likelihood of the other features;
* leave-one-out (L1O): `π₀` is the null proportion of an L0O estimate and, for each feature `i`,
  `θ` maximizes the mixture likelihood of the other features at that `π₀`.

The source introduces the MDL and L1O fits to correct a negative bias of the L0O estimate, which
comes from using `t i` both to fit the parameters and to evaluate the densities at `t i`, and which
can be severe when there are few features (Section 3.2.1). Its Appendix A motivates the MDL fit
by codelengths: `θ‡` minimizes `∑ j, min (-log g θ (t j)) (-log g θ₀ (t j))`, and its Theorem 1
identifies `θ‡` with a maximum-likelihood estimate over the parameter and the null/alternative
labels of the features.

## Main definitions

* `mixtureLikelihood g θ₀ t s θ π₀`: `∏ j ∈ s, (π₀ g θ₀ (t j) + (1 - π₀) g θ (t j))`.
* `mixtureLocalFdr g θ₀ θ π₀ x`: `π₀ g θ₀ x / (π₀ g θ₀ x + (1 - π₀) g θ x)`.
* `IsL0OEstimate`, `IsMDLEstimate`, `IsL1OEstimate`: the three fits, as predicates that admit
  every maximizer and assert no existence.
* `labelledLikelihood g θ₀ t θ b`: `∏ j, g θⱼ (t j)` with `θⱼ = θ₀` when `b j` labels feature `j`
  null and `θⱼ = θ` otherwise.
* `IsCodelengthMinimizer g θ₀ t θ`: `θ` minimizes the codelength sum above.

## Main results

* `mixtureLocalFdr_eq_localFdr`: for a two-groups model with these densities and null
  probability, the plug-in value is the model's local false discovery rate.
* `isMDLEstimate_update`: the MDL estimates for feature `i` do not depend on `t i`.
* `isGreatest_labelledLikelihood`: for positive density values, the largest labelled likelihood
  of `θ` is `exp (-∑ j, min (-log g θ (t j)) (-log g θ₀ (t j)))`.
* `isCodelengthMinimizer_iff`: for positive density values, `θ` minimizes the codelength sum if
  and only if `θ` together with some labels maximizes the labelled likelihood jointly over
  parameters and labels (Theorem 1 of Appendix A, for every minimizer).

## Implementation notes

The family `g` is any real-valued function of the parameter and the statistic, so probability
densities on `ℝ` and probability mass functions both fit. The natural logarithm is used in the
codelengths; the source leaves the base arbitrary, and a logarithm to a base greater than `1`
multiplies the codelength sum by a positive constant, which leaves its minimizers unchanged.
Labels are Boolean, `true` marking a null feature.

## References

* [M. Padilla and D. R. Bickel, *Empirical Bayes methods corrected for small numbers of tests*
  (Sections 1.1, 3.1.2 and 3.2.1; Appendix A)][padilla2012empirical]
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.LeaveOneOutLocalFdr

open Finset MathlibExt.Probability.Statistics.TwoGroupsTesting

variable {Θ X ι : Type*}

/-- **Two-groups mixture likelihood.** Let $g_\theta$, $\theta \in \Theta$, be real functions on a
set $X$, let $\theta_0 \in \Theta$, let $t_j \in X$ be the statistics of features $j \in \iota$,
and let $s$ be a finite set of features. The mixture likelihood on $s$ of $\theta \in \Theta$ and
$\pi_0 \in \mathbb{R}$ is

$$\prod_{j \in s} \bigl(\pi_0\, g_{\theta_0}(t_j) + (1 - \pi_0)\, g_\theta(t_j)\bigr),$$

which is $1$ when $s$ is empty.

Source: introduced here, for the likelihoods of [M. Padilla and D. R. Bickel, *Empirical Bayes
methods corrected for small numbers of tests* (§3.1.2, (10); §3.2.1, (12) and
(14))][padilla2012empirical], which are defined there for probability densities $g_\theta$ of a
parametric family, for $\pi_0 \in [0, 1]$, and for products over all the features or over all
features but one. -/
noncomputable def mixtureLikelihood (g : Θ → X → ℝ) (θ₀ : Θ) (t : ι → X) (s : Finset ι)
    (θ : Θ) (π₀ : ℝ) : ℝ :=
  ∏ j ∈ s, (π₀ * g θ₀ (t j) + (1 - π₀) * g θ (t j))

/-- **Plug-in formula of the local false discovery rate.** Let $g_\theta$,
$\theta \in \Theta$, be real functions on a set $X$ and let $\theta_0 \in \Theta$. For
$\theta \in \Theta$, $\pi_0 \in \mathbb{R}$ and $x \in X$, the value is

$$\frac{\pi_0\, g_{\theta_0}(x)}{\pi_0\, g_{\theta_0}(x) + (1 - \pi_0)\, g_\theta(x)},$$

read as $0$ when the denominator is $0$. At the parameter $\theta_{\rm alt}$ of the affected
features, the null proportion $\pi_0$ and the statistic $x = t_i$ of feature $i$, it is the
local false discovery rate $\psi_i$ of feature $i$; with the parameters of a leave-zero-out
fit, or of an MDL or leave-one-out fit for feature $i$, in place of
$(\theta_{\rm alt}, \pi_0)$, it is the corresponding estimate of $\psi_i$.

Source: introduced here, for the local false discovery rate and its plug-in estimates of
[M. Padilla and D. R. Bickel, *Empirical Bayes methods corrected for small numbers of tests*
(§3.1.2, (9) and (11); §3.2.1, (13) and (15))][padilla2012empirical], which are defined there
for probability densities $g_{\theta_0}$ and $g_\theta$ of a parametric family, for
$\pi_0 \in [0, 1]$, and at the statistic $x = t_i$ of feature $i$. -/
noncomputable def mixtureLocalFdr (g : Θ → X → ℝ) (θ₀ θ : Θ) (π₀ : ℝ) (x : X) : ℝ :=
  π₀ * g θ₀ x / (π₀ * g θ₀ x + (1 - π₀) * g θ x)

section Estimators

variable [Fintype ι] [DecidableEq ι]

/-- **Leave-zero-out estimate.** Let $g_\theta$, $\theta \in \Theta$, be real functions on a set
$X$, let $\theta_0 \in \Theta$, and let $t_j \in X$ be the statistics of the features $j$ of a
finite set $\iota$. A pair $(\theta, \pi_0)$ with $\theta \in \Theta$ and $0 \le \pi_0 \le 1$ is a
leave-zero-out (plain maximum-likelihood) estimate when

$$\prod_{j \in \iota} \bigl(\pi_0'\, g_{\theta_0}(t_j) + (1 - \pi_0')\, g_{\theta'}(t_j)\bigr) \le
\prod_{j \in \iota} \bigl(\pi_0\, g_{\theta_0}(t_j) + (1 - \pi_0)\, g_\theta(t_j)\bigr)$$

for every $\theta' \in \Theta$ and every $\pi_0' \in [0, 1]$. Every maximizer is an estimate, and
the definition asserts no existence.

Source: introduced here, for the leave-zero-out estimate of [M. Padilla and D. R. Bickel,
*Empirical Bayes methods corrected for small numbers of tests* (§3.1.2,
(10))][padilla2012empirical], which is defined there for probability densities $g_\theta$ of a
parametric family, as the maximizing pair over $\Theta \times [0, 1]$ of the likelihood of all
the features. -/
def IsL0OEstimate (g : Θ → X → ℝ) (θ₀ : Θ) (t : ι → X) (θ : Θ) (π₀ : ℝ) : Prop :=
  π₀ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ θ', ∀ π₀' ∈ Set.Icc (0 : ℝ) 1,
    mixtureLikelihood g θ₀ t univ θ' π₀' ≤ mixtureLikelihood g θ₀ t univ θ π₀

/-- **MDL-corrected estimate.** Let $g_\theta$, $\theta \in \Theta$, be real functions on a set
$X$, let $\theta_0 \in \Theta$, and let $t_j \in X$ be the statistics of the features $j$ of a
finite set $\iota$. For a feature $i \in \iota$, a pair $(\theta, \pi_0)$ with $\theta \in \Theta$
and $0 \le \pi_0 \le 1$ is an MDL estimate for feature $i$ when

$$\prod_{j \ne i} \bigl(\pi_0'\, g_{\theta_0}(t_j) + (1 - \pi_0')\, g_{\theta'}(t_j)\bigr) \le
\prod_{j \ne i} \bigl(\pi_0\, g_{\theta_0}(t_j) + (1 - \pi_0)\, g_\theta(t_j)\bigr)$$

for every $\theta' \in \Theta$ and every $\pi_0' \in [0, 1]$, the products running over the
features $j \in \iota$ other than $i$. Every maximizer is an estimate, and the definition
asserts no existence.

Source: introduced here, for the MDL estimate of [M. Padilla and D. R. Bickel, *Empirical Bayes
methods corrected for small numbers of tests* (§3.2.1, (12))][padilla2012empirical], which is
defined there for probability densities $g_\theta$ of a parametric family, as the maximizing pair
over $\Theta \times [0, 1]$ of the likelihood of the features other than $i$. -/
def IsMDLEstimate (g : Θ → X → ℝ) (θ₀ : Θ) (t : ι → X) (i : ι) (θ : Θ) (π₀ : ℝ) : Prop :=
  π₀ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ θ', ∀ π₀' ∈ Set.Icc (0 : ℝ) 1,
    mixtureLikelihood g θ₀ t (univ.erase i) θ' π₀' ≤ mixtureLikelihood g θ₀ t (univ.erase i) θ π₀

/-- **Leave-one-out estimate.** Let $g_\theta$, $\theta \in \Theta$, be real functions on a set
$X$, let $\theta_0 \in \Theta$, and let $t_j \in X$ be the statistics of the features $j$ of a
finite set $\iota$. For a feature $i \in \iota$, a pair $(\theta, \pi_0)$ with $\theta \in \Theta$
is a leave-one-out estimate for feature $i$ when two conditions hold. First, $\pi_0$ is the null
proportion of a leave-zero-out estimate: for some $\theta'' \in \Theta$, $0 \le \pi_0 \le 1$ and
$(\theta'', \pi_0)$ maximizes
$\prod_{j \in \iota} \bigl(\pi_0'\, g_{\theta_0}(t_j) + (1 - \pi_0')\, g_{\theta'}(t_j)\bigr)$
over $\theta' \in \Theta$ and $\pi_0' \in [0, 1]$. Second,

$$\prod_{j \ne i} \bigl(\pi_0\, g_{\theta_0}(t_j) + (1 - \pi_0)\, g_{\theta'}(t_j)\bigr) \le
\prod_{j \ne i} \bigl(\pi_0\, g_{\theta_0}(t_j) + (1 - \pi_0)\, g_\theta(t_j)\bigr)$$

for every $\theta' \in \Theta$, the products running over the features $j \in \iota$ other than
$i$. Every maximizer is an estimate, and the definition asserts no existence.

Source: introduced here, for the leave-one-out estimate of [M. Padilla and D. R. Bickel,
*Empirical Bayes methods corrected for small numbers of tests* (§3.2.1,
(14))][padilla2012empirical], which is defined there for probability densities $g_\theta$ of a
parametric family, with $\theta$ maximizing over $\Theta$ the likelihood of the features other
than $i$ at the null proportion of the leave-zero-out estimate. -/
def IsL1OEstimate (g : Θ → X → ℝ) (θ₀ : Θ) (t : ι → X) (i : ι) (θ : Θ) (π₀ : ℝ) : Prop :=
  (∃ θ'', IsL0OEstimate g θ₀ t θ'' π₀) ∧
    ∀ θ', mixtureLikelihood g θ₀ t (univ.erase i) θ' π₀ ≤
      mixtureLikelihood g θ₀ t (univ.erase i) θ π₀

end Estimators

/-- **Plug-in local false discovery rate as a two-groups model.** Let $g_\theta$,
$\theta \in \Theta$, be real functions on $\mathbb{R}$, let $\theta_0, \theta \in \Theta$ and
$\pi_0 \in \mathbb{R}$. Consider a two-groups model whose prior null probability is $\pi_0$ (so
$0 \le \pi_0 \le 1$), whose null density is $g_{\theta_0}$ and whose non-null density is
$g_\theta$ (both probability densities on $\mathbb{R}$). At every $x \in \mathbb{R}$, its local
false discovery rate $\pi_0\, g_{\theta_0}(x) / f(x)$, with mixture density
$f = \pi_0\, g_{\theta_0} + (1 - \pi_0)\, g_\theta$ and read as $0$ where $f(x) = 0$, equals

$$\frac{\pi_0\, g_{\theta_0}(x)}{\pi_0\, g_{\theta_0}(x) + (1 - \pi_0)\, g_\theta(x)}.$$

Source: [M. Padilla and D. R. Bickel, *Empirical Bayes methods corrected for small numbers of
tests* (§1.1, (2)–(3); §3.1.2, (9))][padilla2012empirical]. -/
theorem mixtureLocalFdr_eq_localFdr {g : Θ → ℝ → ℝ} {θ₀ θ : Θ} {π₀ : ℝ} (M : TwoGroupsModel)
    (hπ₀ : M.π₀ = π₀) (hf₀ : M.f₀ = g θ₀) (hf₁ : M.f₁ = g θ) (x : ℝ) :
    mixtureLocalFdr g θ₀ θ π₀ x = M.localFdr x := by
  rw [TwoGroupsModel.localFdr, TwoGroupsModel.mixtureDensity, hπ₀, hf₀, hf₁, mixtureLocalFdr]

/-- **The MDL fit for a feature does not use that feature's statistic.** Let $g_\theta$,
$\theta \in \Theta$, be real functions on a set $X$, let $\theta_0 \in \Theta$, and let
$t_j \in X$ be the statistics of the features $j$ of a finite set $\iota$. Fix a feature
$i \in \iota$ and a value $x \in X$, and let $t'$ agree with $t$ except that $t'_i = x$. A pair
$(\theta, \pi_0)$ is an MDL estimate for feature $i$ with the statistics $t'$ if and only if it is
one with the statistics $t$; here an MDL estimate for feature $i$ is a pair with
$0 \le \pi_0 \le 1$ that maximizes
$\prod_{j \ne i} \bigl(\pi_0'\, g_{\theta_0}(t_j) + (1 - \pi_0')\, g_{\theta'}(t_j)\bigr)$ over
$\theta' \in \Theta$ and $\pi_0' \in [0, 1]$.

Source: [M. Padilla and D. R. Bickel, *Empirical Bayes methods corrected for small numbers of
tests* (§3.2.1, (12))][padilla2012empirical], which says there, for probability densities, that
the MDL fit removes the dependence of the estimates on $t_i$; the statement for any real
functions is derived here. -/
theorem isMDLEstimate_update [Fintype ι] [DecidableEq ι] (g : Θ → X → ℝ) (θ₀ : Θ) (t : ι → X)
    (i : ι) (x : X) (θ : Θ) (π₀ : ℝ) :
    IsMDLEstimate g θ₀ (Function.update t i x) i θ π₀ ↔ IsMDLEstimate g θ₀ t i θ π₀ := by
  have key : ∀ θ' π₀', mixtureLikelihood g θ₀ (Function.update t i x) (univ.erase i) θ' π₀' =
      mixtureLikelihood g θ₀ t (univ.erase i) θ' π₀' := fun θ' π₀' =>
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  simp only [IsMDLEstimate, key]

section Codelength

variable [Fintype ι]

/-- **Likelihood of a parameter and null/alternative labels.** Let $g_\theta$,
$\theta \in \Theta$, be real functions on a set $X$, let $\theta_0 \in \Theta$, and let
$t_j \in X$ be the statistics of the features $j$ of a finite set $\iota$. Labels
$b_j \in \{\mathrm{true}, \mathrm{false}\}$ mark feature $j$ as null ($b_j = \mathrm{true}$) or
affected ($b_j = \mathrm{false}$). The likelihood of $\theta \in \Theta$ and the labels $b$ is
$\prod_{j \in \iota} g_{\theta_j}(t_j)$, where $\theta_j = \theta_0$ if $b_j = \mathrm{true}$ and
$\theta_j = \theta$ otherwise.

Source: introduced here, for the likelihood in [M. Padilla and D. R. Bickel, *Empirical Bayes
methods corrected for small numbers of tests* (Appendix A, proof of
Theorem 1)][padilla2012empirical], which is taken there for probability densities and for
vectors $(\theta_1, \dots, \theta_N)$ whose entries are each the null or the alternative
parameter. -/
noncomputable def labelledLikelihood (g : Θ → X → ℝ) (θ₀ : Θ) (t : ι → X) (θ : Θ)
    (b : ι → Bool) : ℝ :=
  ∏ j, g (if b j then θ₀ else θ) (t j)

/-- **Codelength minimizer.** Let $g_\theta$, $\theta \in \Theta$, be real functions on a set
$X$, let $\theta_0 \in \Theta$, and let $t_j \in X$ be the statistics of the features $j$ of a
finite set $\iota$. A parameter $\theta^\ddagger \in \Theta$ is a codelength minimizer when it
minimizes

$$\theta \mapsto \sum_{j \in \iota} \min\bigl(-\log g_\theta(t_j),\, -\log g_{\theta_0}(t_j)\bigr)$$

over $\Theta$, where $\log$ is the natural logarithm, extended to all reals by $\log 0 = 0$ and
$\log y = \log |y|$ for $y \ne 0$. Every minimizer counts, and the definition asserts no
existence.

Source: introduced here, for the parameter $\theta^\ddagger$ of [M. Padilla and D. R. Bickel,
*Empirical Bayes methods corrected for small numbers of tests* (Appendix A, (23) and the proof of
Theorem 1)][padilla2012empirical], which is defined there through regrets of probability
densities, with the base of the logarithm left arbitrary; when every value $g_\theta(t_j)$ is
positive, the terms $-\log g_\theta(t_j)$ and $-\log g_{\theta_0}(t_j)$ above are the source's
codelengths, in base $e$. -/
def IsCodelengthMinimizer (g : Θ → X → ℝ) (θ₀ : Θ) (t : ι → X) (θ : Θ) : Prop :=
  ∀ θ', ∑ j, min (-Real.log (g θ (t j))) (-Real.log (g θ₀ (t j))) ≤
    ∑ j, min (-Real.log (g θ' (t j))) (-Real.log (g θ₀ (t j)))

/-- **Largest labelled likelihood.** Let $g_\theta$, $\theta \in \Theta$, be real functions on a
set $X$, let $\theta_0, \theta \in \Theta$, and let $t_j \in X$ be the statistics of the features
$j$ of a finite set $\iota$, with $g_\theta(t_j) > 0$ and $g_{\theta_0}(t_j) > 0$ for every $j$.
Among the likelihoods $\prod_{j \in \iota} g_{\theta_j}(t_j)$ of $\theta$ and labels $b$, where
$\theta_j = \theta_0$ for the features that $b$ labels null and $\theta_j = \theta$ for the
others, the largest exists and equals

$$\exp\Bigl(-\sum_{j \in \iota}
\min\bigl(-\log g_\theta(t_j),\, -\log g_{\theta_0}(t_j)\bigr)\Bigr),$$

with $\log$ the natural logarithm.

Source: [M. Padilla and D. R. Bickel, *Empirical Bayes methods corrected for small numbers of
tests* (Appendix A, proof of Theorem 1)][padilla2012empirical], which takes this step there for
probability densities; the statement for any positive values is derived here. -/
theorem isGreatest_labelledLikelihood {g : Θ → X → ℝ} {θ₀ θ : Θ} {t : ι → X}
    (hθ : ∀ j, 0 < g θ (t j)) (hθ₀ : ∀ j, 0 < g θ₀ (t j)) :
    IsGreatest (Set.range (labelledLikelihood g θ₀ t θ))
      (Real.exp (-∑ j, min (-Real.log (g θ (t j))) (-Real.log (g θ₀ (t j))))) := by
  have hmax : Real.exp (-∑ j, min (-Real.log (g θ (t j))) (-Real.log (g θ₀ (t j)))) =
      ∏ j, max (g θ (t j)) (g θ₀ (t j)) := by
    simp_rw [min_neg_neg, Finset.sum_neg_distrib, neg_neg, Real.exp_sum,
      Real.exp_monotone.map_max, Real.exp_log (hθ _), Real.exp_log (hθ₀ _)]
  rw [hmax]
  refine ⟨⟨fun j => decide (g θ (t j) ≤ g θ₀ (t j)), prod_congr rfl fun j _ => ?_⟩, ?_⟩
  · by_cases h : g θ (t j) ≤ g θ₀ (t j)
    · simp [h]
    · simp [h, le_of_not_ge h]
  · rintro _ ⟨b, rfl⟩
    refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
    · cases b j
      · exact (hθ j).le
      · exact (hθ₀ j).le
    · cases b j
      · exact le_max_left _ _
      · exact le_max_right _ _

/-- **The codelength minimizer is a joint maximum-likelihood estimate.** Let $g_\theta$,
$\theta \in \Theta$, be real functions on a set $X$, let $\theta_0 \in \Theta$, and let
$t_j \in X$ be the statistics of the features $j$ of a finite set $\iota$, with
$g_\theta(t_j) > 0$ for every $\theta \in \Theta$ and every $j$. For labels $b$ marking each
feature null or affected, write $L(\theta, b) = \prod_{j \in \iota} g_{\theta_j}(t_j)$, where
$\theta_j = \theta_0$ for the features that $b$ labels null and $\theta_j = \theta$ for the
others. Then $\theta^\ddagger \in \Theta$ minimizes

$$\theta \mapsto \sum_{j \in \iota} \min\bigl(-\log g_\theta(t_j),\, -\log g_{\theta_0}(t_j)\bigr)$$

over $\Theta$ ($\log$ the natural logarithm) if and only if there are labels $b^\ddagger$ such
that $L(\theta, b) \le L(\theta^\ddagger, b^\ddagger)$ for every $\theta \in \Theta$ and all
labels $b$.

Source: [M. Padilla and D. R. Bickel, *Empirical Bayes methods corrected for small numbers of
tests* (Appendix A, Theorem 1 and its proof)][padilla2012empirical], which is stated there for
a unique $\theta^\ddagger$, as the maximum-likelihood estimate of $\theta_{\rm alt}$ when the
statistics are independent with densities $g_{\theta_j}$,
$\theta_j \in \{\theta_0, \theta_{\rm alt}\}$, and $\theta_0 \ne \theta_{\rm alt}$; the
statement for every minimizer and for any positive values is derived here. -/
theorem isCodelengthMinimizer_iff {g : Θ → X → ℝ} {θ₀ : Θ} {t : ι → X}
    (hg : ∀ θ j, 0 < g θ (t j)) (θ : Θ) :
    IsCodelengthMinimizer g θ₀ t θ ↔
      ∃ b, ∀ θ' b', labelledLikelihood g θ₀ t θ' b' ≤ labelledLikelihood g θ₀ t θ b := by
  have hG := fun θ' => isGreatest_labelledLikelihood (θ₀ := θ₀) (t := t) (hg θ') (hg θ₀)
  have hmin : IsCodelengthMinimizer g θ₀ t θ ↔ ∀ θ',
      Real.exp (-∑ j, min (-Real.log (g θ' (t j))) (-Real.log (g θ₀ (t j)))) ≤
        Real.exp (-∑ j, min (-Real.log (g θ (t j))) (-Real.log (g θ₀ (t j)))) := by
    simp only [IsCodelengthMinimizer, Real.exp_le_exp, neg_le_neg_iff]
  rw [hmin]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (hG θ).1
    refine ⟨b, fun θ' b' => ?_⟩
    rw [hb]
    exact ((hG θ').2 ⟨b', rfl⟩).trans (h θ')
  · rintro ⟨b, hb⟩ θ'
    obtain ⟨b', hb'⟩ := (hG θ').1
    rw [← hb']
    exact (hb θ' b').trans ((hG θ).2 ⟨b, rfl⟩)

end Codelength

end MathlibExt.Probability.Statistics.LeaveOneOutLocalFdr
