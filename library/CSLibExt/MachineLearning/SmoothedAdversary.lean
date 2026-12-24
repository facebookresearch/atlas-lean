/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineClassification
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Smoothed adversaries in online learning

In smoothed online learning, the adversary of online binary classification may not choose the
instances freely: in every round it chooses the distribution from which the instance is drawn, and
a fixed base measure `μ` bounds that distribution, which may put on a measurable set no more than
`1/σ` times the mass that `μ` gives it. This file defines

* `IsSmooth μ σ D`: the measure `D` is `σ`-smooth with respect to `μ`;
* `historyLaw κ n`: the measure on the first `n` examples built round by round from kernels
  `κ t`, which an adaptive adversary applies to the examples so far; it is their law when every
  `κ t s` is a probability measure;
* `IsSmoothAdversary μ σ κ`: the marginal on the instances of every `κ t s` is `σ`-smooth with
  respect to `μ`;
* `expectedRegret A H κ T`: the integral, against `historyLaw κ T`, of the regret of an online
  learner `A` against a class `H` (`OnlineClassification.regret`), its expected regret when every
  `κ t s` is a probability measure.

## References

* [N. Haghtalab, T. Roughgarden and A. Shetty, *Smoothed Analysis of Online and Differentially
  Private Learning*][haghtalab2020smoothed]
-/

@[expose] public section

namespace Cslib.MachineLearning.SmoothedAdversary

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- **σ-smooth measure.**
Let $\mu$ and $D$ be measures on a measurable space $X$ and let $\sigma \in [0, \infty]$. The
measure $D$ is $\sigma$-smooth with respect to $\mu$ when $D(E) \le \mu(E)/\sigma$ for every
measurable set $E \subseteq X$; equivalently, $D \le \sigma^{-1}\mu$ as measures. The quotient is
taken in $[0, \infty]$, where $a/0 = \infty$ for $a > 0$, $0/0 = 0$ and $a/\infty = 0$ for every
$a$. So for $\sigma = 1$ the condition is $D \le \mu$, for $\sigma = 0$ it says only that $D$
vanishes on the measurable sets on which $\mu$ vanishes, and for $\sigma = \infty$ only $D = 0$
satisfies it.

Source: introduced here, for any measures $\mu$ and $D$ and any $\sigma \in [0, \infty]$, as the
$\sigma$-smoothness of [N. Haghtalab, T. Roughgarden and A. Shetty, *Smoothed Analysis of Online
and Differentially Private Learning* (§2, pp. 3–4)][haghtalab2020smoothed], which is defined
there for a distribution on instance–label pairs, as the bound $\sigma^{-1}u$ on the density of
its marginal on the instances, where $u$ is the density of the uniform distribution (p. 3), and in
the same way for a distribution on the instances (p. 4). -/
def IsSmooth (μ : Measure X) (σ : ℝ≥0∞) (D : Measure X) : Prop :=
  ∀ E, MeasurableSet E → D E ≤ μ E / σ

/-- **Measure of the examples of an adaptive adversary.**
In online binary classification, an adaptive adversary chooses the example $(x_{t+1}, y_{t+1})$
of each round, an instance $x_{t+1} \in X$ with its label $y_{t+1} \in \{0, 1\}$, through a
kernel $\kappa_t$ applied to the examples $s = ((x_1, y_1), \dots, (x_t, y_t))$ of the earlier
rounds. For any kernels $\kappa_t$ from $(X \times \{0, 1\})^t$ to $X \times \{0, 1\}$, this is
the measure on $(X \times \{0, 1\})^n$ built round by round: for $n = 0$ it is the point mass at
the empty sequence, and for $n + 1$ it is the composition of the measure for $n$ with the kernel
$\kappa_n$, each new example appended to the earlier ones. If some $\kappa_t$ is not an s-finite
kernel, it is the zero measure for every $n > t$, by the convention of the composition. When
every $\kappa_t(s)$ is a probability measure, it is the law of the first $n$ examples. In Lean,
labels are Booleans, false standing for $0$ and true for $1$; rounds are counted from $0$, so the
coordinate $t$ of a sequence holds the example of round $t + 1$ and `κ t` is the kernel of round
$t + 1$.

Source: introduced here, for any kernels $\kappa_t$, as the law of the adaptive random process
$s \sim \mathcal{D}$ of [N. Haghtalab, T. Roughgarden and A. Shetty, *Smoothed Analysis of Online
and Differentially Private Learning* (§2, p. 3)][haghtalab2020smoothed], which is defined there
for an adversary that draws each example from a $\sigma$-smooth distribution chosen after the
earlier examples and the hypotheses that the learner played. -/
noncomputable def historyLaw (κ : (t : ℕ) → Kernel (Fin t → X × Bool) (X × Bool)) :
    (n : ℕ) → Measure (Fin n → X × Bool)
  | 0 => Measure.dirac default
  | n + 1 => (historyLaw κ n ⊗ₘ κ n).map fun p ↦ Fin.snoc p.1 p.2

/-- **Smoothed adaptive adversary.**
Let $\mu$ be a measure on a measurable space $X$ and let $\sigma \in [0, \infty]$. In online
binary classification, an adaptive adversary chooses the example $(x_{t+1}, y_{t+1})$ of each
round through a kernel $\kappa_t$ from the examples $s$ of the earlier rounds to
$X \times \{0, 1\}$. Any kernels $\kappa_t$ form a $\sigma$-smooth adversary with respect to $\mu$
when, after any earlier examples $s$, the marginal of $\kappa_t(s)$ on $X$ is $\sigma$-smooth with
respect to $\mu$ (`IsSmooth`), that is, $\kappa_t(s)(E \times \{0, 1\}) \le \mu(E)/\sigma$ for
every measurable set $E \subseteq X$, the quotient taken in $[0, \infty]$ with $a/0 = \infty$ for
$a > 0$, $0/0 = 0$ and $a/\infty = 0$. When every $\kappa_t(s)$ is a probability measure, this
marginal is the law of the instance $x_{t+1}$. The labels are not constrained: they may depend on
the earlier examples and on the instance.

Source: introduced here, for any measure $\mu$, any $\sigma \in [0, \infty]$ and any kernels, as
the adaptive $\sigma$-smooth adversary of [N. Haghtalab, T. Roughgarden and A. Shetty, *Smoothed
Analysis of Online and Differentially Private Learning* (§2, p. 3)][haghtalab2020smoothed], which
is defined there for distributions, with the uniform distribution as the base measure, and also
lets the distributions depend on the hypotheses that the learner played. -/
def IsSmoothAdversary (μ : Measure X) (σ : ℝ≥0∞)
    (κ : (t : ℕ) → Kernel (Fin t → X × Bool) (X × Bool)) : Prop :=
  ∀ t (s : Fin t → X × Bool), IsSmooth μ σ (κ t s).fst

/-- **Expected regret of a learner facing an adaptive adversary.**
In online binary classification over $T$ rounds, let an adaptive adversary choose the example
$(x_{t+1}, y_{t+1})$ of each round through a kernel $\kappa_t$, any kernel, from the examples $s$
of the earlier rounds to $X \times \{0, 1\}$, and let a randomized online learner $A$ output in
each round the probability $p_t \in [0, 1]$ with which it predicts $1$, computed from the earlier
examples and the current instance. For a class $H$ of hypotheses $h : X \to \{0, 1\}$, this is the
integral, against the measure `historyLaw κ T` on the sequences $S$ of $T$ examples, of the regret
of $A$ against $H$ on $S$ (`regret`),

$$\int \Bigl(\, \sum_{t=1}^T \lvert p_t - y_t \rvert - \min_{h \in H} \sum_{t=1}^T
\mathbf{1}[h(x_t) \ne y_t] \Bigr) \, dS,$$

with the minimum read as $0$ when $H$ is empty. When every $\kappa_t(s)$ is a probability measure,
it is the expected regret of $A$ against $H$. The integral is a Bochner integral, so it is $0$
when the regret is not integrable. The adversary sees the earlier examples, and so the
probabilities $p_t$ computed from them, but not the outcomes of the learner's random predictions,
whose expected number of mistakes the regret counts.

Source: introduced here, for any learner $A$, class $H$ and kernels $\kappa_t$, as the expected
regret $\mathbb{E}[\mathrm{Regret}(A, \mathcal{D})]$ of [N. Haghtalab, T. Roughgarden and
A. Shetty, *Smoothed Analysis of Online and Differentially Private Learning*
(§2, p. 3)][haghtalab2020smoothed], which is defined there with an adaptive $\sigma$-smooth
adversary that also sees the hypotheses that the learner played, for a learner that plays a
hypothesis $h_t$ in each round, and for labels in $\{+1, -1\}$. -/
noncomputable def expectedRegret (A : List (X × Bool) → X → unitInterval) (H : Set (X → Bool))
    (κ : (t : ℕ) → Kernel (Fin t → X × Bool) (X × Bool)) (T : ℕ) : ℝ :=
  ∫ s, OnlineClassification.regret A H (List.ofFn s) ∂historyLaw κ T

end Cslib.MachineLearning.SmoothedAdversary
