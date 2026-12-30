/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Singular primary canard of a three-timescale fold system

Near the fold of the three-timescale model of Jalics, Krupa and Rotstein, a rescaling gives the
system $\bar x' = -\bar y + \bar x^2$, $\bar y' = \bar x - \bar z$,
$\bar z' = \bar\mu + a\bar x + b\bar z$. This file states that it has a non-constant polynomial
solution exactly at one parameter value $\bar\mu_0$, and that this solution is, up to a shift of
time, the only solution that is algebraic both as $t \to -\infty$ and as $t \to +\infty$.

## References

* J. Jalics, M. Krupa and H. G. Rotstein, "Mixed-mode oscillations in a three time-scale system of
  ODEs motivated by a neuronal model", *Dynamical Systems* 25 (2010), 445–482,
  https://doi.org/10.1080/14689360903535760.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.ThreeTimescaleCanardWanted

open Filter Polynomial

/-- A solution on all of $\mathbb{R}$ of the fold-region system

$$\bar x' = -\bar y + \bar x^2, \qquad \bar y' = \bar x - \bar z, \qquad
\bar z' = \bar\mu + a\bar x + b\bar z,$$

with parameters $a$, $b$ and $\bar\mu$.

Source: J. Jalics, M. Krupa and H. G. Rotstein, "Mixed-mode oscillations in a three time-scale
system of ODEs motivated by a neuronal model", *Dynamical Systems* 25 (2010), 445–482,
https://doi.org/10.1080/14689360903535760; numbering as in arXiv:0804.0829, Section III
("The microscope"). -/
def IsFoldSolution (a b μ : ℝ) (x y z : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (-y t + x t ^ 2) t ∧ HasDerivAt y (x t - z t) t ∧
    HasDerivAt z (μ + a * x t + b * z t) t

/-- A curve $t \mapsto (\bar x(t), \bar y(t), \bar z(t))$ whose three coordinates are
polynomial functions of $t$ with real coefficients. -/
def IsPolynomialCurve (x y z : ℝ → ℝ) : Prop :=
  ∃ p q r : ℝ[X], (∀ t, x t = p.eval t) ∧ (∀ t, y t = q.eval t) ∧ (∀ t, z t = r.eval t)

/-- A curve $t \mapsto (\bar x(t), \bar y(t), \bar z(t))$ that is not constant: it takes two
different values. -/
def IsNonconstantCurve (x y z : ℝ → ℝ) : Prop :=
  ∃ s t, (x s, y s, z s) ≠ (x t, y t, z t)

/-- A curve that is algebraic as $t \to -\infty$ along the attracting side: $\bar x(t) \to -\infty$
as $t \to -\infty$, no faster than a polynomial, in the sense that for some $C$ and $N$,
$|\bar x(t)| + |\bar y(t)| + |\bar z(t)| \le C(1 + |t|)^N$ for all $t \le 0$.

Source: J. Jalics, M. Krupa and H. G. Rotstein, "Mixed-mode oscillations in a three time-scale
system of ODEs motivated by a neuronal model", *Dynamical Systems* 25 (2010), 445–482,
https://doi.org/10.1080/14689360903535760; numbering as in arXiv:0804.0829, Section III
("Special solution"). -/
def IsAlgebraicAtBot (x y z : ℝ → ℝ) : Prop :=
  Tendsto x atBot atBot ∧
    ∃ C : ℝ, ∃ N : ℕ, ∀ t ≤ 0, |x t| + |y t| + |z t| ≤ C * (1 + |t|) ^ N

/-- A curve that is algebraic as $t \to +\infty$ along the repelling side: $\bar x(t) \to +\infty$
as $t \to +\infty$, no faster than a polynomial, in the sense that for some $C$ and $N$,
$|\bar x(t)| + |\bar y(t)| + |\bar z(t)| \le C(1 + |t|)^N$ for all $t \ge 0$.

Source: J. Jalics, M. Krupa and H. G. Rotstein, "Mixed-mode oscillations in a three time-scale
system of ODEs motivated by a neuronal model", *Dynamical Systems* 25 (2010), 445–482,
https://doi.org/10.1080/14689360903535760; numbering as in arXiv:0804.0829, Section III
("Special solution", remark on solutions algebraic as $t \to \infty$). -/
def IsAlgebraicAtTop (x y z : ℝ → ℝ) : Prop :=
  Tendsto x atTop atTop ∧
    ∃ C : ℝ, ∃ N : ℕ, ∀ t ≥ 0, |x t| + |y t| + |z t| ≤ C * (1 + |t|) ^ N

/-- **Polynomial singular canard of the fold-region system.**
Let $0 < a < -b$, and consider the fold-region system of `IsFoldSolution`,
$\bar x' = -\bar y + \bar x^2$, $\bar y' = \bar x - \bar z$,
$\bar z' = \bar\mu + a\bar x + b\bar z$. Write

$$\bar\mu_0 = -\frac{a(a+b)}{2b^2}, \qquad \alpha = \frac{a+b}{2b}.$$

Then:

1. for every $\bar\mu$, the system has a non-constant solution on $\mathbb{R}$ whose coordinates
   are polynomials in $t$ if and only if $\bar\mu = \bar\mu_0$;
2. for $\bar\mu = \bar\mu_0$, the non-constant polynomial solutions are exactly the curves
   $\bar x(t) = \bar x_0 + \alpha t$, $\bar y(t) = (\bar x_0 + \alpha t)^2 - \alpha$,
   $\bar z(t) = (1 - 2\alpha)(\bar x_0 + \alpha t)$ with $\bar x_0 \in \mathbb{R}$;
3. for $\bar\mu = \bar\mu_0$, the solutions on $\mathbb{R}$ that are algebraic both as
   $t \to -\infty$ (`IsAlgebraicAtBot`: $\bar x \to -\infty$ with polynomially bounded
   coordinates) and as $t \to +\infty$ (`IsAlgebraicAtTop`: $\bar x \to +\infty$ with
   polynomially bounded coordinates) are exactly these curves.

These curves are the time shifts of one solution, which the source calls a singular primary
canard.

Source: J. Jalics, M. Krupa and H. G. Rotstein, "Mixed-mode oscillations in a three time-scale
system of ODEs motivated by a neuronal model", *Dynamical Systems* 25 (2010), 445–482,
https://doi.org/10.1080/14689360903535760; numbering as in arXiv:0804.0829, Section III
("Special solution", with its remark on solutions algebraic as $t \to \infty$). -/
public theorem_wanted fold_polynomial_canard (a b : ℝ) (ha : 0 < a) (hab : a < -b) :
    let μ₀ := -(a * (a + b)) / (2 * b ^ 2)
    let α := (a + b) / (2 * b)
    let IsCanard : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun x y z =>
      ∃ x₀ : ℝ, (x = fun t => x₀ + α * t) ∧ (y = fun t => (x₀ + α * t) ^ 2 - α) ∧
        (z = fun t => (1 - 2 * α) * (x₀ + α * t))
    (∀ μ : ℝ, (∃ x y z : ℝ → ℝ, IsFoldSolution a b μ x y z ∧ IsPolynomialCurve x y z ∧
        IsNonconstantCurve x y z) ↔ μ = μ₀) ∧
      (∀ x y z : ℝ → ℝ, IsFoldSolution a b μ₀ x y z ∧ IsPolynomialCurve x y z ∧
        IsNonconstantCurve x y z ↔ IsCanard x y z) ∧
      (∀ x y z : ℝ → ℝ, IsFoldSolution a b μ₀ x y z ∧ IsAlgebraicAtBot x y z ∧
        IsAlgebraicAtTop x y z ↔ IsCanard x y z)

end WantedExt.Biology.Neuroscience.ThreeTimescaleCanardWanted
