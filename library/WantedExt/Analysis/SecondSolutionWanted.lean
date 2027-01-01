/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section

namespace WantedExt.Analysis.SecondSolutionWanted

open MeasureTheory

/-- **A second solution from one nonvanishing solution.** Let $I \subseteq \mathbb{R}$ be
an open interval, possibly unbounded, and let $p,q : \mathbb{R} \to \mathbb{R}$ be continuous
on $I$. Suppose $y_1 : \mathbb{R} \to \mathbb{R}$ is of class $C^2$ on $I$, satisfies
$y_1''(x)+p(x)y_1'(x)+q(x)y_1(x)=0$ for every $x \in I$, and has no zeros in $I$.
For $a \in I$, define
$y_2(x)=y_1(x)\int_a^x \exp\!\left(-\int_a^t p(s)\,ds\right)/y_1(t)^2\,dt$,
using oriented Lebesgue integrals. Then $y_2$ is of class $C^2$ on $I$ and satisfies
$y_2''(x)+p(x)y_2'(x)+q(x)y_2(x)=0$ there. The restrictions of $y_1$ and $y_2$ to $I$
are linearly independent over $\mathbb{R}$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (edition 6, version
6.12, §2.1, the reduction-of-order formula, p. 82; its solution property, for $y_1$ without zeros,
is Exercise 2.1.8, p. 83)][lebl2026diffyqs]. The $C^2$ regularity, the fixed base point $a$ and the
linear independence for general $p, q$ are this formalization's. -/
theorem_wanted second_solution
    (I : Set ℝ) (hI_open : IsOpen I) (hI_interval : Set.OrdConnected I)
    (p q y₁ : ℝ → ℝ) (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    (hy₁ : ContDiffOn ℝ 2 y₁ I)
    (hy₁_eq : ∀ x ∈ I, deriv (deriv y₁) x + p x * deriv y₁ x + q x * y₁ x = 0)
    (hy₁_ne : ∀ x ∈ I, y₁ x ≠ 0) (a : ℝ) (ha : a ∈ I) :
    let y₂ : ℝ → ℝ := fun x =>
      y₁ x * ∫ t in a..x, Real.exp (-(∫ s in a..t, p s)) / (y₁ t) ^ 2
    ContDiffOn ℝ 2 y₂ I ∧
      (∀ x ∈ I, deriv (deriv y₂) x + p x * deriv y₂ x + q x * y₂ x = 0) ∧
      LinearIndependent ℝ ![fun x : I => y₁ x, fun x : I => y₂ x]

end WantedExt.Analysis.SecondSolutionWanted
