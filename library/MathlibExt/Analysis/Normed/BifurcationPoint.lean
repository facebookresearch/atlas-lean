/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Bifurcation points from a branch of zeros

A parameter $\mu_*$ is a bifurcation point of the equation $F(x, \mu) = 0$ from a branch $b$ when
solutions off the branch accumulate at the point $(b(\mu_*), \mu_*)$.

## Main definitions

* `MathlibExt.Analysis.Normed.BifurcationPoint.IsBifurcationPoint`: a bifurcation point from a
  branch.

## Implementation notes

The branch is a function on the subtype of the parameter set $I$.

Related declarations:
`MathlibExt.Biology.Dynamics.TuringBranchesPDE.lyapunovSchmidt_patternBranch`,
`MathlibExt.Analysis.Calculus.FoldZeros.saddle_node_zeros` and
`MathlibExt.Analysis.ODE.HopfBifurcationFinThree.hopf_bifurcation_fin_three`.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Analysis.Normed.BifurcationPoint

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- **Bifurcation point from a branch of zeros.** Let $X$ and $Y$ be normed abelian groups,
$F : X \times \mathbb{R} \to Y$, $I \subseteq \mathbb{R}$ and $b : I \to X$. A parameter
$\mu_* \in I$ is a bifurcation point from the branch $b$ if there are states $x_j \in X$ and
parameters $\mu_j \in I$ such that $F(x_j, \mu_j) = 0$, $x_j \ne b(\mu_j)$, $\mu_j \to \mu_*$ and
$\|x_j - b(\mu_*)\| \to 0$. The definition does not use that $X$ and $Y$ are complete real normed
spaces, that $F$ and $b$ are smooth, that $I$ is an open interval, or that $F(b(\mu), \mu) = 0$
for $\mu \in I$.

Source: [J. K. Hunter and B. Nachtergaele, *Applied Analysis* (Chapter 13, §13.4, (13.33) and the
branch and bifurcation definitions following it, printed p. 399)][hunter2001applied] (not read;
unverified). -/
def IsBifurcationPoint (F : X × ℝ → Y) {I : Set ℝ} (b : I → X) (μs : I) : Prop :=
  ∃ (x : ℕ → X) (μ : ℕ → I), (∀ j, F (x j, μ j) = 0 ∧ x j ≠ b (μ j)) ∧
    Tendsto (fun j => (μ j : ℝ)) atTop (𝓝 (μs : ℝ)) ∧
    Tendsto (fun j => ‖x j - b μs‖) atTop (𝓝 0)

end MathlibExt.Analysis.Normed.BifurcationPoint
