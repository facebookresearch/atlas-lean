/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.NeymanPearson
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace MathlibExt.Probability.Statistics.Tradeoff

open MeasureTheory

/-- Let $\Omega$ be a measurable space, $P$ a measure on $\Omega$, and $\varphi$ a test, a function
from $\Omega$ to $[0, 1]$. The type I error of $\varphi$ is $\int \varphi \, dP$. An integral of a
function that is not integrable is taken to be $0$, for example when $\varphi$ is not almost
everywhere equal to a measurable function, or when $P$ is infinite and $\varphi \equiv 1$ (the type
I error is then $0$, not $\infty$). When $P$ is a probability measure and $\varphi$ is measurable,
this is the probability of rejecting the null distribution $P$.

Source: J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, Section 2.1,
JRSS Series B 84 (2022), arXiv:1905.02383. -/
noncomputable def typeIError {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (φ : Ω → Set.Icc (0 : ℝ) 1) : ℝ :=
  ∫ x, (φ x).val ∂P

/-- Let $\Omega$ be a measurable space, $Q$ a measure on $\Omega$, and $\varphi$ a test, a function
from $\Omega$ to $[0, 1]$. The type II error of $\varphi$ is $1 - \int \varphi \, dQ$. An integral
of a function that is not integrable is taken to be $0$, for example when $\varphi$ is not almost
everywhere equal to a measurable function, or when $Q$ is infinite and $\varphi \equiv 1$. When $Q$
is a probability measure and $\varphi$ is measurable, this is the probability of accepting under the
alternative $Q$.

Source: J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, Section 2.1,
JRSS Series B 84 (2022), arXiv:1905.02383. -/
noncomputable def typeIIError {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (φ : Ω → Set.Icc (0 : ℝ) 1) : ℝ :=
  1 - ∫ x, (φ x).val ∂Q

/-- Let $\Omega$ be a measurable space and $P$ and $Q$ measures on $\Omega$. The trade-off function
$T(P, Q)$ assigns to each level $\alpha \in [0, 1]$ the infimum of the type II errors
$1 - \int \varphi \, dQ$ over the measurable tests $\varphi : \Omega \to [0, 1]$ whose type I error
$\int \varphi \, dP$ is at most $\alpha$. An integral of a function that is not integrable is taken
to be $0$, and the infimum of a set of reals that is not bounded below is taken to be $0$. Neither
case arises when $P$ and $Q$ are finite: every measurable test is then integrable, and every type II
error is at least $1 - Q(\Omega)$. For probability measures $P$ and $Q$ this is the trade-off
function $T(P, Q)$ of the source. Trade-off functions are ordered pointwise: $g \le f$ means
$g(\alpha) \le f(\alpha)$ at every level $\alpha$, so a larger trade-off function means harder
discrimination.

Source: Dong, Roth and Su, *Gaussian Differential Privacy*, Definition 2.1,
JRSS Series B 84 (2022), arXiv:1905.02383. -/
noncomputable def tradeoff {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  sInf {β : ℝ | ∃ φ : Ω → Set.Icc (0 : ℝ) 1,
    Measurable φ ∧ typeIError P φ ≤ α.val ∧ typeIIError Q φ = β}

-- The optimality step is `NeymanPearson.neyman_pearson_dominated_two_simple`.
/-- **Likelihood-ratio attainment of the trade-off function.** Let $\Omega$ be a measurable space,
$P$ and $Q$ probability measures on $\Omega$, and $p$ and $q$ measurable, nonnegative real densities
of $P$ and $Q$ with respect to $P + Q$. For a test $\varphi : \Omega \to [0, 1]$, its type I error
is $\int \varphi \, dP$ and its type II error is $1 - \int \varphi \, dQ$; the trade-off function
$T(P, Q)(\alpha)$ is the infimum of the type II errors of the measurable tests of type I error at
most $\alpha$. At every level $\alpha \in (0, 1]$ there are a threshold $k \ge 0$, a constant
$r \in [0, 1]$ and a measurable test $\varphi^*$ with $\varphi^*(x) = 1$ where $q(x) > k\,p(x)$,
$\varphi^*(x) = 0$ where $q(x) < k\,p(x)$ and $\varphi^*(x) = r$ where $q(x) = k\,p(x)$, whose type
I error is exactly $\alpha$ and whose type II error equals $T(P, Q)(\alpha)$ and is at most that of
every measurable test of type I error at most $\alpha$. At level $\alpha = 1$ one can take $k = 0$,
$r = 1$ and $\varphi^* \equiv 1$, the test that always rejects. At level $0$, the test equal to $1$
on $\{p = 0 < q\}$ and to $0$ elsewhere, the infinite-threshold test, is measurable, has type I
error $0$, and its type II error equals $T(P, Q)(0)$; no finite threshold is needed there.

Source: J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, the remark after
Definition 2.1 (a likelihood-ratio rule attains the infimum) and the proof of Proposition 2.2 (such
a rule rejects where $q$ is large against $p$), JRSS Series B 84 (2022), arXiv:1905.02383. The
source does not prove that a finite threshold suffices at positive levels. -/
theorem_wanted tradeoff_likelihood_ratio_attainment
    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (p q : Ω → ℝ)
    (_hp : Measurable p) (_hq : Measurable q) (_hp0 : ∀ x, 0 ≤ p x) (_hq0 : ∀ x, 0 ≤ q x)
    (_hP : P = (P + Q).withDensity (fun x => ENNReal.ofReal (p x)))
    (_hQ : Q = (P + Q).withDensity (fun x => ENNReal.ofReal (q x))) :
    (∀ α : Set.Icc (0 : ℝ) 1, 0 < α.val →
      ∃ (k : ℝ) (r : Set.Icc (0 : ℝ) 1) (φstar : Ω → Set.Icc (0 : ℝ) 1),
        0 ≤ k ∧ Measurable φstar ∧
        (∀ x, k * p x < q x → (φstar x).val = 1) ∧
        (∀ x, q x < k * p x → (φstar x).val = 0) ∧
        (∀ x, q x = k * p x → (φstar x).val = r.val) ∧
        typeIError P φstar = α.val ∧
        typeIIError Q φstar = tradeoff P Q α ∧
        (∀ φ : Ω → Set.Icc (0 : ℝ) 1, Measurable φ →
          typeIError P φ ≤ α.val → typeIIError Q φstar ≤ typeIIError Q φ) ∧
        (α.val = 1 → k = 0 ∧ r.val = 1 ∧ ∀ x, (φstar x).val = 1)) ∧
    (∃ φzero : Ω → Set.Icc (0 : ℝ) 1,
      Measurable φzero ∧
      (∀ x, (φzero x).val =
        Set.indicator {y | p y = 0 ∧ 0 < q y} (fun _ => (1 : ℝ)) x) ∧
      typeIError P φzero = 0 ∧
      typeIIError Q φzero = tradeoff P Q ⟨0, by norm_num⟩)

/-- **Size-zero tests vanish where the null density is positive.** Let $\Omega$ be a measurable
space, $P$ a probability measure and $Q$ a measure on $\Omega$, and $p$ a measurable, nonnegative
real density of $P$ with respect to $P + Q$. Every measurable test $\varphi : \Omega \to [0, 1]$
whose type I error $\int \varphi \, dP$ is $0$ vanishes $(P + Q)$-almost everywhere on the set
$\{p > 0\}$.

Source: J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, JRSS Series B 84 (2022),
arXiv:1905.02383. The source does not prove this. -/
theorem_wanted typeIError_eq_zero_ae_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] (p : Ω → ℝ)
    (_hp : Measurable p) (_hp0 : ∀ x, 0 ≤ p x)
    (_hP : P = (P + Q).withDensity (fun x => ENNReal.ofReal (p x)))
    (φ : Ω → Set.Icc (0 : ℝ) 1) (_hφ : Measurable φ) (_h0 : typeIError P φ = 0) :
    ∀ᵐ x ∂(P + Q), 0 < p x → (φ x).val = 0

/-- **Trade-off function of equal distributions.** Let $\Omega$ be a measurable space and $P$ a
probability measure on $\Omega$. Here $T(P, Q)(\alpha)$ is the trade-off function: the infimum of
the type II errors $1 - \int \varphi \, dQ$ over the measurable tests $\varphi : \Omega \to [0, 1]$
whose type I error $\int \varphi \, dP$ is at most $\alpha$. For every level $\alpha \in [0, 1]$,
$T(P, P)(\alpha) = 1 - \alpha$.

Source: J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, Section 3.1,
JRSS Series B 84 (2022), arXiv:1905.02383. -/
theorem_wanted tradeoff_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (α : Set.Icc (0 : ℝ) 1) :
    tradeoff P P α = 1 - α.val

end MathlibExt.Probability.Statistics.Tradeoff

end
