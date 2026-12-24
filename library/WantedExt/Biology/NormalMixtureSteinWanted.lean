/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import MathlibExt.Probability.KolmogorovDistance

/-!
# Stein bounds for normal mixtures

Conditioning on the identity from the original space to the same set equipped with the
sub-σ-algebra `G` gives the regular conditional distribution given `G`. Only the target of
`X`, not the underlying probability space, needs to be standard Borel.
-/

open MeasureTheory
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)
open scoped ENNReal

namespace ProbabilityTheory

/-- **Stein bounds for a conditionally normal random variable.** Let $X$ be a measurable real
random variable on a probability space with $\mathbb E[X^2]<\infty$. For a sub-σ-algebra
$\mathcal G$, write $M=\mathbb E[X\mid\mathcal G]$ and $V=\operatorname{Var}(X\mid\mathcal G)$.
Suppose the regular conditional law of $X$ given $\mathcal G$ is $N(M,V)$ almost surely, with
zero variance interpreted as a point mass. Set $\mu=\mathbb E[X]$, $\sigma^2=\mathbb E[V]>0$,
$\sigma=\sqrt{\mathbb E[V]}$, $V_E=\operatorname{Var}(M)$ and $V_V=\operatorname{Var}(V)$.
The Kolmogorov distance to the normal law with this mean and variance satisfies

$$
d_K(\mathcal L(X),N(\mu,\sigma^2)) \le
\frac{\sqrt{V_V}}{\sigma^2}+\frac{V_E}{\sigma^2}
+\sqrt{\frac{2}{\pi}}\frac{\sqrt{V_E}\,V_V^{1/4}}{\sigma^2}.
$$

For the standardized variable the order-one Wasserstein distance satisfies

$$
W_1\big(\mathcal L((X-\mu)/\sigma),N(0,1)\big) \le
\sqrt{\frac{2}{\pi}}\frac{V_V^{3/4}}{\sigma^3}
+\frac{\sqrt{V_E}\sqrt{V_V}}{\sigma^3}+\frac{V_E}{\sigma^2}
+\sqrt{\frac{2}{\pi}}\frac{\sqrt{V_E}\,V_V^{1/4}}{\sigma^2}.
$$

Both inequalities use extended nonnegative reals: if $V_V=\infty$ both bounds are infinite.

Source: [K. Bartoszek and T. Erhardsson, *Normal approximation for mixtures of normal
distributions and the evolution of phenotypic traits*, Advances in Applied Probability 53
(2021), 162–188 (not read; unverified); numbering of arXiv:1912.03561v2
(version read: Theorems 2.1 and 2.2, pp. 6 and 11)][bartoszek2021normal]. -/
theorem_wanted steinBounds_of_condDistrib_eq_gaussianReal {Ω : Type*} (G : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (X : Ω → ℝ) :
    let p := (P : Measure Ω)
    G ≤ mΩ → Measurable[mΩ] X → Integrable (fun ω ↦ X ω ^ 2) p →
    let M := p[X | G]
    let V := Var[X; p | G]
    (∀ᵐ ω ∂p, @condDistrib Ω Ω ℝ _ _ _ mΩ G X id p _ ω =
      gaussianReal (M ω) (V ω).toNNReal) →
    let μ := p[X]
    let σ₂ := p[V]
    0 < σ₂ →
    let σ := Real.sqrt σ₂
    let s := ENNReal.ofReal σ
    let vE := eVar[M; p]
    let vV := eVar[V; p]
    let c := ENNReal.ofReal (Real.sqrt (2 / Real.pi))
    kolmogorovDistance (P.map X) ⟨gaussianReal μ σ₂.toNNReal, inferInstance⟩ ≤
      vV ^ (1 / 2 : ℝ) / s ^ 2 + vE / s ^ 2 + c * vE ^ (1 / 2 : ℝ) * vV ^ (1 / 4 : ℝ) / s ^ 2 ∧
    wasserstein 1 (P.map fun ω ↦ (X ω - μ) / σ) ⟨gaussianReal 0 1, inferInstance⟩ ≤
      c * vV ^ (3 / 4 : ℝ) / s ^ 3 + vE ^ (1 / 2 : ℝ) * vV ^ (1 / 2 : ℝ) / s ^ 3 +
      vE / s ^ 2 + c * vE ^ (1 / 2 : ℝ) * vV ^ (1 / 4 : ℝ) / s ^ 2

/-- **Kolmogorov bound for two normal laws.** For real means $m,\mu$ and positive standard
deviations $\tau,\sigma$, the Kolmogorov distance satisfies

$$
d_K(N(m,\tau^2),N(\mu,\sigma^2)) \le
\frac{|\sigma^2-\tau^2|}{\sigma^2} + \frac{\sqrt{2\pi}}{4\sigma}|\mu-m|.
$$

Source: [K. Bartoszek and T. Erhardsson, *Normal approximation for mixtures of normal
distributions and the evolution of phenotypic traits*, Advances in Applied Probability 53
(2021), 162–188 (not read; unverified); numbering of arXiv:1912.03561v2
(version read: Remark 2.1, p. 10)][bartoszek2021normal]. -/
theorem_wanted kolmogorovDistance_gaussianReal_le (m μ τ σ : ℝ) :
    0 < τ → 0 < σ →
    kolmogorovDistance ⟨gaussianReal m (τ ^ 2).toNNReal, inferInstance⟩
      ⟨gaussianReal μ (σ ^ 2).toNNReal, inferInstance⟩ ≤
      ENNReal.ofReal (|σ ^ 2 - τ ^ 2| / σ ^ 2 + Real.sqrt (2 * Real.pi) / (4 * σ) * |μ - m|)

end ProbabilityTheory
