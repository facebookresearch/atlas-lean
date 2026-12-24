/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.NetworkedPartialCorrelation

/-!
# Covariance decomposition over the paths of the concentration graph

Jones and West decompose every covariance `σ_xy` with `x ≠ y` of a positive definite covariance
matrix into the weights of the paths from `x` to `y` in a graph implied by the concentration
matrix; `σ_xx` is the weight of the one-vertex path. Roverato and Castelo observe that the
networked partial correlation may lie outside `[-1, 1]` (not read; unverified). The path weights
and the networked partial correlation are those of
`MathlibExt.Probability.Statistics.NetworkedPartialCorrelation`.

## References

* [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
  analysis of genetic interactions* (Sections 2 and 3)
  (not read; unverified)][roverato2016networked], the arXiv preprint, version 3.
-/

@[expose] public section

open Matrix SimpleGraph

namespace WantedExt.Probability.Statistics.NetworkedPartialCorrelationWanted

open MathlibExt.Probability.Statistics.NetworkedPartialCorrelation
open MathlibExt.Probability.Statistics.GaussianGraphicalModel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Covariance decomposition over paths (Jones and West).** Let $\Sigma = (\sigma_{uv})$ be a
positive definite matrix indexed by a finite set $V$, with inverse $K = \Sigma^{-1} =
(\kappa_{uv})$, and let $G$ be a simple graph on $V$ implied by $K$: $\kappa_{uv} = 0$ for all
distinct non-adjacent vertices $u, v$ (for instance the concentration graph). Then for all
distinct $x, y \in V$,

$$\sigma_{xy} = \sum_{\pi \in \Pi_{xy}} w(\pi, \Sigma),$$

where $\Pi_{xy}$ is the set of paths from $x$ to $y$ in $G$ and $w(\pi, \Sigma)$ is the weight of
$\pi$ (`pathWeight`). For $x = y$ the sum is the weight $\sigma_{xx}$ of the one-vertex path
(`sum_pathWeight_self`). The source's paths have at least two vertices (Section 2.1)
(not read; unverified).

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to
the analysis of genetic interactions* (Section 2.1 and Section 2.2, Theorem 2.1, Eq.
(3)) (not read; unverified)][roverato2016networked], after Jones and West. -/
theorem_wanted covariance_eq_sum_pathWeight {S : Matrix V V ℝ} (hS : S.PosDef)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSupportedOn G S⁻¹) {x y : V} (hxy : x ≠ y) :
    S x y = ∑ p : G.Path x y, pathWeight S p.1

/-- **The networked partial correlation can exceed $1$ in absolute value.** There is a positive
definite matrix $\Sigma$ indexed by $\{x, y\} \sqcup R$, for a finite set $R$ and with $x$ and $y$
the coordinates $0$ and $1$ of the first block, whose networked partial correlation
$\psi_{xy \cdot (R)}$ satisfies $|\psi_{xy \cdot (R)}| > 1$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to
the analysis of genetic interactions* (Section 3, after Eq. (9), and Example
3.1) (not read; unverified)][roverato2016networked]. -/
theorem_wanted exists_one_lt_abs_networkedPartialCorrelation :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ),
      S.PosDef ∧ 1 < |networkedPartialCorrelation S|

end WantedExt.Probability.Statistics.NetworkedPartialCorrelationWanted
