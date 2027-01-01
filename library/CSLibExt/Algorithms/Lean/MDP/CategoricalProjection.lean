/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.CramerDistance
public import CSLibExt.Algorithms.Lean.MDP.ReturnDistribution
public import MathlibExt.Probability.CategoricalProjection
import MathlibExt.Probability.CategoricalProjectionCramer

/-!
# The categorical projection of a return-distribution function

The categorical projection `MathlibExt.Probability.CategoricalProjection.categoricalProj` of a
Borel probability measure on `ℝ` onto a fixed grid acts componentwise on return-distribution
functions.

## Main definitions

* `ReturnDistribution.categoricalProjection`: the projection of each component of a
  return-distribution function.

## Main statements

* `ReturnDistribution.categoricalProjection_mem_gridMeasures`: each component of the projection
  is a probability measure on the grid.
* `ReturnDistribution.supCramerDistance_categoricalProjection_le`: the projection does not expand
  the supremum Cramér metric.

## References

* M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
  Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 3.3.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution

open MathlibExt.Analysis.Integration MathlibExt.Probability.CategoricalProjection
  MathlibExt.Probability.CramerDistance

variable {S A : Type*} {a b : ℝ}

/-- **Categorical projection of a return-distribution function.** Let $\mathcal{X}$ and
$\mathcal{A}$ be sets of states and actions, not necessarily finite or nonempty, and fix a grid
$a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. The categorical projection acts
componentwise on return-distribution functions: for
$\eta \in \mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$, $\Pi_{\mathcal{C}} \eta$ is the
return-distribution function with
$(\Pi_{\mathcal{C}} \eta)^{(x,a)} = \Pi_{\mathcal{C}} \eta^{(x,a)}$ for every state–action pair
$(x, a)$, where $\Pi_{\mathcal{C}}$ on the right is the categorical projection of a Borel
probability measure on $\mathbb{R}$ (`categoricalProj`).

In Lean it is `η.categoricalProjection P` for a partition `P : Partition a b` of $[a, b]$ with the
points $z_i$; each component lies on the grid (`categoricalProjection_mem_gridMeasures`).

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 3.3 (p. 5).
The paper uses finite state and action spaces (Section 2.1) and an equally spaced grid
(Section 3.1); the definition here drops those restrictions. In the paper's setting: "In
general we will abuse notation, and use $\Pi_{\mathcal{C}}$ to denote the projection operator for
individual distributions, and also the operator on return distribution functions

$$\mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}} \to \mathcal{P}^{\mathcal{X} \times
  \mathcal{A}},$$

which applies the former projection to each distribution in the return distribution function." -/
noncomputable def categoricalProjection (η : ReturnDistribution S A) (P : Partition a b) :
    ReturnDistribution S A :=
  fun s a ↦ categoricalProj P (η s a)

@[simp] theorem categoricalProjection_apply (η : ReturnDistribution S A) (P : Partition a b)
    (s : S) (x : A) : η.categoricalProjection P s x = categoricalProj P (η s x) :=
  rfl

/-- **The categorical projection of a return-distribution function lies on its grid.** Let
$\mathcal{X}$ and $\mathcal{A}$ be sets of states and actions, not necessarily finite or nonempty,
and fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. For every
return-distribution function $\eta$ and every state–action pair $(x, a)$, the component
$(\Pi_{\mathcal{C}} \eta)^{(x,a)}$ of its categorical projection (`categoricalProjection`) is a
probability measure on $\{z_1, \dots, z_K\}$: it lies in $\mathscr{P}_{\mathcal{C}}$
(`gridMeasures`). -/
theorem categoricalProjection_mem_gridMeasures (η : ReturnDistribution S A) (P : Partition a b)
    (s : S) (x : A) : η.categoricalProjection P s x ∈ gridMeasures P :=
  categoricalProj_mem_gridMeasures P (η s x)

/-- **The categorical projection does not expand the supremum Cramér metric, for every grid of K ≥ 1
points.** Let $\mathcal{X}$ and $\mathcal{A}$ be sets of states and actions, not necessarily finite
or nonempty, and fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. For all
return-distribution functions $\eta$ and $\mu$, the supremum Cramér metric satisfies
$\bar\ell_2(\Pi_{\mathcal{C}} \eta, \Pi_{\mathcal{C}} \mu) \le \bar\ell_2(\eta, \mu)$ in
$[0, \infty]$.

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018; derived here from the bound for
each component. -/
theorem supCramerDistance_categoricalProjection_le (η μ : ReturnDistribution S A)
    (P : Partition a b) :
    supCramerDistance (η.categoricalProjection P) (μ.categoricalProjection P) ≤
      supCramerDistance η μ :=
  iSup₂_mono fun _ _ ↦ cramerDistance_categoricalProj_le P _ _

end Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution
