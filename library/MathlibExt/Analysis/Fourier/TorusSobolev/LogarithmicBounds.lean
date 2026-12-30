/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.TorusSobolev.Basic

/-!
# One-log and double-log bounds on actual torus functions

The coefficients quantify uniformly over the zero-mean functions whose frequency
ratio is at least `1`. That ratio guard keeps the logarithms in their source domain,
and it already excludes zero gradient energy and puts the function in the full
spectral `H²` class. These definitions assert no sharpness or existence theorem.
-/

@[expose] public section

noncomputable section

namespace TorusSobolev

/-- **One-log bound with coefficient $c$ and constant $K$.** For real numbers $c$ and $K$, the
one-log bound holds when every continuous function $u : \mathbb{T} \to \mathbb{R}$ on the torus
$\mathbb{T} = (\mathbb{R}/2\pi\mathbb{Z})^2$ that has mean zero and has frequency ratio
$\delta(u) \ge 1$ (the Laplacian energy divided by the gradient energy $E(u)$) satisfies, at every
point $x \in \mathbb{T}$,
$$u(x)^2 \le c\,E(u)\bigl(\log\delta(u) + K\bigr).$$

The condition $\delta(u) \ge 1$ already forces $E(u) > 0$ and $u \in H^2$, so the bound for
zero-mean $H^2$ functions with positive gradient energy is this same bound. -/
def OneLogBound (c K : ℝ) : Prop :=
  ∀ u : C(Torus, ℝ), mean u = 0 → 1 ≤ frequencyRatio u →
    ∀ x : Torus, (u x) ^ 2 ≤ c * gradientEnergy u * (Real.log (frequencyRatio u) + K)

/-- The double-log coefficient with the endpoint-safe `1 + log δ`. -/
def DoubleLogBound (a L : ℝ) : Prop :=
  ∀ u : C(Torus, ℝ), mean u = 0 → 1 ≤ frequencyRatio u →
    ∀ x : Torus, (u x) ^ 2 ≤ gradientEnergy u / (4 * Real.pi) *
      (Real.log (frequencyRatio u) + a * Real.log (1 + Real.log (frequencyRatio u)) + L)

/-- **Optimal one-log coefficient.** The infimum, taken in the extended reals, of all real
numbers $c$ for which there is a real constant $K$ such that the one-log bound with
coefficient $c$ and constant $K$ holds. It is $+\infty$ when no such $c$ exists. -/
def oneLogLeadingCoefficientInfimum : EReal :=
  sInf ((fun c : ℝ ↦ (c : EReal)) '' {c | ∃ K : ℝ, OneLogBound c K})

end TorusSobolev
