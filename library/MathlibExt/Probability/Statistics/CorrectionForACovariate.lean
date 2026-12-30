/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# Correcting a score for a covariate

A score is the sum of a quantity of interest, a direct effect of a covariate and a noise. A common
remedy for the direct effect is to fit the score by a line in the covariate and to subtract the
fitted effect. What does this remove, and what does it leave?

The random variables $Q$, $L$ and $\varepsilon$ are square-integrable, $\operatorname{Var} L > 0$
and $\operatorname{Cov}(\varepsilon, L) = 0$; the score is $S = Q + \beta L + \varepsilon$, its
slope on $L$ is $b = \operatorname{Cov}(S, L)/\operatorname{Var} L$ and the corrected score is
$S - bL$.

* `slope_eq_add_cov_div`: $b = \beta + \operatorname{Cov}(Q, L)/\operatorname{Var} L$, so
  $b = \beta$ exactly when $\operatorname{Cov}(Q, L) = 0$ and $b > \beta$ exactly when
  $\operatorname{Cov}(Q, L) > 0$.
* `corrected_eq`: $S - bL = Q - (\operatorname{Cov}(Q, L)/\operatorname{Var} L) L + \varepsilon$,
  which is uncorrelated with $L$ and, for fixed $Q$, $L$, $\varepsilon$, the same for every $\beta$.
* `corrected_lt_iff`: for two noise-free scores $q_k + \beta l_k$ with real numbers $q_1, q_2$ and
  $l_1 < l_2$, corrected with the slope $b$, the corrected values rank the first above the second
  exactly when $q_2 - q_1 < (\operatorname{Cov}(Q, L)/\operatorname{Var} L)(l_2 - l_1)$; for
  $q_1 = q_2$, exactly when $\operatorname{Cov}(Q, L) > 0$.
* `slope_of_added_length`: for arbitrary real functions $Q$ and $L$ on a probability space and
  square-integrable $D$, $\varepsilon_0$, $\varepsilon_1$ with $\operatorname{Var} D \ne 0$ and
  $\operatorname{Cov}(\varepsilon_0, D) = \operatorname{Cov}(\varepsilon_1, D) = 0$, the slope on
  $D$ of the difference of $Q + \beta(L + D) + \varepsilon_1$ and $Q + \beta L + \varepsilon_0$ is
  $\beta$.

**Reading.** Under the assumptions of the first three theorems, let $Q$ be the quality of a random
answer and $L$ its length. Subtracting $bL$ cancels the direct term $\beta L$ and also takes
$(\operatorname{Cov}(Q, L)/\operatorname{Var} L)L$ away from the quality. The subtracted coefficient
is exactly $\beta$ if and only if quality and length are uncorrelated; it is larger than $\beta$
when their covariance is positive and smaller when it is negative. For fixed $Q$, $L$ and
$\varepsilon$ the corrected score is the same for every $\beta$: the population slope is
$\beta + \operatorname{Cov}(Q, L)/\operatorname{Var} L$, and the slope alone does not tell these two
terms apart. When $\operatorname{Cov}(Q, L) > 0$ the correction ranks a shorter answer above a
longer one of equal quality, and above a longer and better one when the gain in quality is less than
$\operatorname{Cov}(Q, L)/\operatorname{Var} L$ times the gain in length (noise-free scores). To
measure $\beta$ in the paired-score model, keep $Q$ and $\beta$ fixed and change the length from $L$
to $L + D$: when $D$ and the two noises are square-integrable, the noises are uncorrelated with $D$
and $\operatorname{Var} D \ne 0$, the slope of the score difference on $D$ is $\beta$, whatever the
dependence of $D$ on quality and length. Noises independent of $D$ are uncorrelated with it (not
formalized). Not claimed: the error of a slope estimated from a sample, nonlinear effects, the
logistic form for pairs, that a change of the length leaves the quality unchanged in practice.

## References

* Wooldridge, *Introductory Econometrics*, omitted-variable bias; MIT 14.32 Econometrics (not read;
  unverified).
* W. A. Fuller, *Measurement Error Models*, Wiley (1987), Chapter 1 (not read; unverified).
* B. D. O. Anderson and J. B. Moore, *Optimal Filtering*, §5.2, Theorems 2.1 and 2.3 (nonsingular
  case), <https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF#page=103> (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.Statistics.CorrectionForACovariate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- The covariance of the score with the length.
private theorem cov_score {Q L ε : Ω → ℝ} (hQ : MemLp Q 2 μ) (hL : MemLp L 2 μ)
    (hε : MemLp ε 2 μ) (β : ℝ) :
    cov[fun ω ↦ Q ω + β * L ω + ε ω, L; μ] =
      cov[Q, L; μ] + β * Var[L; μ] + cov[ε, L; μ] := by
  have hβL : MemLp (fun ω ↦ β * L ω) 2 μ := hL.const_mul β
  change cov[(Q + fun ω ↦ β * L ω) + ε, L; μ] = _
  rw [covariance_add_left (hQ.add hβL) hε hL, covariance_add_left hQ hβL hL,
    covariance_const_mul_left, covariance_self hL.aemeasurable]

-- The slope of the score on the length.
private theorem slope_score {Q L ε : Ω → ℝ} (hQ : MemLp Q 2 μ) (hL : MemLp L 2 μ)
    (hε : MemLp ε 2 μ) (hεL : cov[ε, L; μ] = 0) (hV : 0 < Var[L; μ]) (β : ℝ) :
    cov[fun ω ↦ Q ω + β * L ω + ε ω, L; μ] / Var[L; μ] = β + cov[Q, L; μ] / Var[L; μ] := by
  rw [cov_score hQ hL hε, hεL]
  field_simp
  ring

/-- **For $S = Q + \beta L + \varepsilon$ with square-integrable $Q$, $L$, $\varepsilon$,
$\operatorname{Var} L > 0$ and $\operatorname{Cov}(\varepsilon, L) = 0$, the slope of $S$ on $L$ is
$b = \beta + \operatorname{Cov}(Q, L)/\operatorname{Var} L$; it equals $\beta$ exactly when
$\operatorname{Cov}(Q, L) = 0$ and exceeds $\beta$ exactly when $\operatorname{Cov}(Q, L) > 0$.**
Let $Q$, $L$ and $\varepsilon$ be square-integrable real random variables on a probability space,
with $\operatorname{Var} L > 0$ and $\operatorname{Cov}(\varepsilon, L) = 0$; let $\beta$ be a real
number, $S = Q + \beta L + \varepsilon$ and $b = \operatorname{Cov}(S, L)/\operatorname{Var} L$, the
slope of $S$ on $L$. Then:

1. $b = \beta + \operatorname{Cov}(Q, L)/\operatorname{Var} L$;
2. $b = \beta$ exactly when $\operatorname{Cov}(Q, L) = 0$;
3. $\beta < b$ exactly when $\operatorname{Cov}(Q, L) > 0$.

Source: derived here, except that item 1, on a finite set of points with equal weights and with
$\varepsilon$ orthogonal to the constants, to $L$ and to $Q$, is a case of the omitted-variable
formula for samples, with $Q$ as the omitted variable of coefficient $1$: Wooldridge, *Introductory
Econometrics*, omitted-variable bias; MIT 14.32 Econometrics (not read; unverified); and that, when
$\operatorname{Cov}(Q, L) = 0$, the equality $b = \beta$ of item 2 is the case of a regressor $L$
observed without error and the equation error $Q + \varepsilon$ of the population form of the
attenuation result: W. A. Fuller, *Measurement Error Models*, Wiley (1987), Chapter 1 (not read;
unverified). -/
theorem slope_eq_add_cov_div {Q L ε : Ω → ℝ} (hQ : MemLp Q 2 μ) (hL : MemLp L 2 μ)
    (hε : MemLp ε 2 μ) (hεL : cov[ε, L; μ] = 0) (hV : 0 < Var[L; μ]) (β : ℝ) :
    let S : Ω → ℝ := fun ω ↦ Q ω + β * L ω + ε ω
    cov[S, L; μ] / Var[L; μ] = β + cov[Q, L; μ] / Var[L; μ] ∧
      (cov[S, L; μ] / Var[L; μ] = β ↔ cov[Q, L; μ] = 0) ∧
      (β < cov[S, L; μ] / Var[L; μ] ↔ 0 < cov[Q, L; μ]) := by
  intro S
  have h := slope_score hQ hL hε hεL hV β
  refine ⟨h, ?_, ?_⟩
  · rw [h, add_eq_left, div_eq_zero_iff, or_iff_left hV.ne']
  · rw [h, lt_add_iff_pos_right, div_pos_iff_of_pos_right hV]

/-- **For $S = Q + \beta L + \varepsilon$ with square-integrable $Q$, $L$, $\varepsilon$,
$\operatorname{Var} L > 0$ and $\operatorname{Cov}(\varepsilon, L) = 0$, the corrected score
$S - bL$ is $Q - (\operatorname{Cov}(Q, L)/\operatorname{Var} L) L + \varepsilon$, is uncorrelated
with $L$, and is the same for every $\beta$.** Let $Q$, $L$ and $\varepsilon$ be square-integrable
real random variables on a probability space, with $\operatorname{Var} L > 0$ and
$\operatorname{Cov}(\varepsilon, L) = 0$; let $\beta$ be a real number,
$S = Q + \beta L + \varepsilon$ and $b = \operatorname{Cov}(S, L)/\operatorname{Var} L$, the slope
of $S$ on $L$. Then:

1. $S - bL = Q - (\operatorname{Cov}(Q, L)/\operatorname{Var} L) L + \varepsilon$ at every point;
2. $\operatorname{Cov}(S - bL, L) = 0$;
3. for every real $\beta'$, the corrected score of $Q + \beta' L + \varepsilon$ equals $S - bL$ at
   every point.

Source: derived here, except that item 2 follows from the covariance conclusion for the optimal
affine residual with the target $S$ and one observation $L$; subtracting the fitted intercept does
not change this covariance: B. D. O. Anderson and J. B. Moore, *Optimal Filtering*, §5.2, Theorems
2.1 and 2.3 (nonsingular case), <https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF#page=103>
(not read; unverified). -/
theorem corrected_eq {Q L ε : Ω → ℝ} (hQ : MemLp Q 2 μ) (hL : MemLp L 2 μ)
    (hε : MemLp ε 2 μ) (hεL : cov[ε, L; μ] = 0) (hV : 0 < Var[L; μ]) (β : ℝ) :
    let S : Ω → ℝ := fun ω ↦ Q ω + β * L ω + ε ω
    let b := cov[S, L; μ] / Var[L; μ]
    (∀ ω, S ω - b * L ω = Q ω - cov[Q, L; μ] / Var[L; μ] * L ω + ε ω) ∧
      cov[fun ω ↦ S ω - b * L ω, L; μ] = 0 ∧
      ∀ β' : ℝ, ∀ ω, (Q ω + β' * L ω + ε ω) -
        cov[fun ω ↦ Q ω + β' * L ω + ε ω, L; μ] / Var[L; μ] * L ω = S ω - b * L ω := by
  intro S b
  -- The corrected score for any taste `β'` of the judge.
  have hform : ∀ β' : ℝ, ∀ ω, (Q ω + β' * L ω + ε ω) -
      cov[fun ω ↦ Q ω + β' * L ω + ε ω, L; μ] / Var[L; μ] * L ω =
        Q ω - cov[Q, L; μ] / Var[L; μ] * L ω + ε ω := by
    intro β' ω
    rw [slope_score hQ hL hε hεL hV β']
    ring
  refine ⟨hform β, ?_, fun β' ω ↦ (hform β' ω).trans (hform β ω).symm⟩
  have hS : MemLp S 2 μ := ((hQ.add (hL.const_mul β)).add hε)
  change cov[S - fun ω ↦ b * L ω, L; μ] = 0
  rw [covariance_sub_left hS (hL.const_mul b) hL, covariance_const_mul_left,
    covariance_self hL.aemeasurable]
  change cov[S, L; μ] - cov[S, L; μ] / Var[L; μ] * Var[L; μ] = 0
  rw [div_mul_cancel₀ _ hV.ne', sub_self]

/-- **For $S = Q + \beta L + \varepsilon$ with square-integrable $Q$, $L$, $\varepsilon$,
$\operatorname{Var} L > 0$ and $\operatorname{Cov}(\varepsilon, L) = 0$, and two noise-free scores
$q_k + \beta l_k$ with real numbers $q_1, q_2$ and $l_1 < l_2$, corrected with the slope of $S$ on
$L$, the corrected value of the first exceeds that of the second exactly when
$q_2 - q_1 < (\operatorname{Cov}(Q, L)/\operatorname{Var} L)(l_2 - l_1)$, and, for $q_1 = q_2$,
exactly when $\operatorname{Cov}(Q, L) > 0$.** Let $Q$, $L$ and $\varepsilon$ be square-integrable
real random variables on a probability space, with $\operatorname{Var} L > 0$ and
$\operatorname{Cov}(\varepsilon, L) = 0$; let $\beta$ be a real number,
$S = Q + \beta L + \varepsilon$ and $b = \operatorname{Cov}(S, L)/\operatorname{Var} L$, the slope
of $S$ on $L$. For real numbers $q_1, q_2$ and $l_1 < l_2$, the corrected values of two items with
scores $q_k + \beta l_k$ (no noise) are $q_k + \beta l_k - b l_k$. Then:

1. $q_2 + \beta l_2 - b l_2 < q_1 + \beta l_1 - b l_1$ exactly when
   $q_2 - q_1 < (\operatorname{Cov}(Q, L)/\operatorname{Var} L)(l_2 - l_1)$;
2. if $q_1 = q_2$, then $q_2 + \beta l_2 - b l_2 < q_1 + \beta l_1 - b l_1$ exactly when
   $\operatorname{Cov}(Q, L) > 0$.

Source: derived here. -/
theorem corrected_lt_iff {Q L ε : Ω → ℝ} (hQ : MemLp Q 2 μ) (hL : MemLp L 2 μ)
    (hε : MemLp ε 2 μ) (hεL : cov[ε, L; μ] = 0) (hV : 0 < Var[L; μ]) (β : ℝ)
    {q₁ q₂ l₁ l₂ : ℝ} (hl : l₁ < l₂) :
    let b := cov[fun ω ↦ Q ω + β * L ω + ε ω, L; μ] / Var[L; μ]
    (q₂ + β * l₂ - b * l₂ < q₁ + β * l₁ - b * l₁ ↔
        q₂ - q₁ < cov[Q, L; μ] / Var[L; μ] * (l₂ - l₁)) ∧
      (q₁ = q₂ → (q₂ + β * l₂ - b * l₂ < q₁ + β * l₁ - b * l₁ ↔ 0 < cov[Q, L; μ])) := by
  intro b
  have hb : b = β + cov[Q, L; μ] / Var[L; μ] := slope_score hQ hL hε hεL hV β
  have h1 : q₂ + β * l₂ - b * l₂ < q₁ + β * l₁ - b * l₁ ↔
      q₂ - q₁ < cov[Q, L; μ] / Var[L; μ] * (l₂ - l₁) := by
    rw [hb]
    constructor <;> intro h <;> linarith
  refine ⟨h1, fun hq ↦ ?_⟩
  rw [h1, hq, sub_self, mul_pos_iff_of_pos_right (sub_pos.2 hl),
    div_pos_iff_of_pos_right hV]

/-- **For arbitrary real functions $Q$ and $L$ on a probability space, square-integrable $D$,
$\varepsilon_0$, $\varepsilon_1$ with
$\operatorname{Cov}(\varepsilon_0, D) = \operatorname{Cov}(\varepsilon_1, D) = 0$ and
$\operatorname{Var} D \ne 0$, the slope on $D$ of the difference of
$Q + \beta(L + D) + \varepsilon_1$ and $Q + \beta L + \varepsilon_0$ is $\beta$.** Let $Q$ and $L$
be arbitrary real functions on a probability space, $D$, $\varepsilon_0$ and $\varepsilon_1$
square-integrable real random variables with $\operatorname{Cov}(\varepsilon_0, D) = 0$,
$\operatorname{Cov}(\varepsilon_1, D) = 0$ and $\operatorname{Var} D \ne 0$, and $\beta$ a real
number. Let $S_0 = Q + \beta L + \varepsilon_0$ and $S_1 = Q + \beta(L + D) + \varepsilon_1$. Then
$\operatorname{Cov}(S_1 - S_0, D)/\operatorname{Var} D = \beta$.

Source: the reduction to $S_1 - S_0 = \beta D + (\varepsilon_1 - \varepsilon_0)$ is derived here.
The resulting identity is the case of the population form of the attenuation result with the
regressor $D$ observed without error, the intercept $0$ and the equation error
$\varepsilon_1 - \varepsilon_0$: W. A. Fuller, *Measurement Error Models*, Wiley (1987), Chapter 1
(not read; unverified). -/
theorem slope_of_added_length (Q L : Ω → ℝ) {D ε₀ ε₁ : Ω → ℝ} (hD : MemLp D 2 μ)
    (hε₀ : MemLp ε₀ 2 μ) (hε₁ : MemLp ε₁ 2 μ) (h₀ : cov[ε₀, D; μ] = 0)
    (h₁ : cov[ε₁, D; μ] = 0) (hV : Var[D; μ] ≠ 0) (β : ℝ) :
    cov[fun ω ↦ (Q ω + β * (L ω + D ω) + ε₁ ω) - (Q ω + β * L ω + ε₀ ω), D; μ] / Var[D; μ] =
      β := by
  have hfun : (fun ω ↦ (Q ω + β * (L ω + D ω) + ε₁ ω) - (Q ω + β * L ω + ε₀ ω)) =
      (fun ω ↦ β * D ω) + (ε₁ - ε₀) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hfun, covariance_add_left (hD.const_mul β) (hε₁.sub hε₀) hD, covariance_const_mul_left,
    covariance_self hD.aemeasurable, covariance_sub_left hε₁ hε₀ hD, h₀, h₁, sub_zero, add_zero,
    mul_div_assoc, div_self hV, mul_one]

end MathlibExt.Probability.Statistics.CorrectionForACovariate
