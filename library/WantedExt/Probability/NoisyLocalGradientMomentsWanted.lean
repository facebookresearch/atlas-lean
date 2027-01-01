/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

/-!
# Conditional moments of a noisy minibatch gradient

The target concerns the conditional mean and mean squared error of a gradient estimate
from a sample without replacement with independent Gaussian noise.
-/

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- Let $R,d,m$ be positive integers with $m \le R$. Let $F$ be the arithmetic mean of $R$
differentiable functions $f_j : \mathbb R^d \to \mathbb R$ and suppose its gradient is
Lipschitz. For a random vector $Y$ in $\mathbb R^d$, suppose each $\nabla f_j(Y)$ has Euclidean
norm at most $C > 0$ almost surely. At each $x$, assume the average over $j$ of
$\|\nabla f_j(x) - \nabla F(x)\|_2^2$ is at most $\varsigma^2$, with $\varsigma \ge 0$.
Choose a uniformly random subset $A$ of $m$ indices independently of $Y$. Add to the average of
$\nabla f_j(Y)$ over $A$ a centered Gaussian vector independent of $(Y,A)$ with covariance
$(2C\sigma_g/m)^2 I_d$, where $\sigma_g > 0$. Conditional on $Y$, the resulting vector has mean
$\nabla F(Y)$ and expected squared Euclidean distance from $\nabla F(Y)$ at most
$\varsigma^2/m + 8C^2d\sigma_g^2/m^2$, almost surely.

Source: [M. Noble, A. Bellet, and A. Dieuleveut, *Differentially Private Federated Learning
on Heterogeneous Data*, AISTATS (2022), PMLR 151
(Appendix C.1, Lemma C.1)][noble22a] (not read; unverified). -/
public theorem_wanted noisy_local_gradient_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R d m : ℕ} (_hR : 0 < R) (_hd : 0 < d) (_hm : 0 < m) (_hmR : m ≤ R)
    (f : Fin R → EuclideanSpace ℝ (Fin d) → ℝ) (_hf : ∀ j, Differentiable ℝ (f j))
    (Y : Ω → EuclideanSpace ℝ (Fin d)) (_hY : Measurable Y)
    (A : Ω → Finset (Fin R)) (_hA : Measurable A)
    (Z : Ω → EuclideanSpace ℝ (Fin d)) (_hZ : Measurable Z)
    {C ς σg : ℝ} (_hC : 0 < C) (_hς : 0 ≤ ς) (_hσg : 0 < σg)
    (_hbound : ∀ j, ∀ᵐ ω ∂P, ‖gradient (f j) (Y ω)‖ ≤ C)
    (_huniform : P.map A = Measure.uniformOfFinset (Finset.univ.powersetCard m))
    (_hindep : IndepFun A Y P)
    (_hgauss : P.map Z = multivariateGaussian 0 (((2 * C * σg / m) ^ 2 : ℝ) • 1))
    (_hnoise : IndepFun Z (fun ω ↦ (Y ω, A ω)) P) :
    let F := fun x ↦ (R : ℝ)⁻¹ * ∑ j, f j x
    (∃ L : ℝ≥0, LipschitzWith L (gradient F)) →
    (∀ x, (R : ℝ)⁻¹ * ∑ j, ‖gradient (f j) x - gradient F x‖ ^ 2 ≤ ς ^ 2) →
    let H := fun ω ↦ (m : ℝ)⁻¹ • (∑ j ∈ A ω, gradient (f j) (Y ω)) + Z ω
    let mY := MeasurableSpace.comap Y inferInstance
    ∀ᵐ ω ∂P, P[H | mY] ω = gradient F (Y ω) ∧
      P[fun w ↦ ‖H w - gradient F (Y w)‖ ^ 2 | mY] ω ≤
        ς ^ 2 / m + 8 * C ^ 2 * d * σg ^ 2 / (m : ℝ) ^ 2

end ProbabilityTheory
