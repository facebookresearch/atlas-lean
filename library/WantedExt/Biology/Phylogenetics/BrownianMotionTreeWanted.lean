/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.BrownianMotionTree

/-!
# Maximum-likelihood degree of Brownian motion tree models

The target combines the star count, invariance under rerooting and relabelling, and the
concentration and score formulas in edge coordinates.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.BrownianMotionTree

open Finset
open scoped symmDiff
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (internalNodes children)
open Domains.Biology.Phylogenetics.BrownianMotionTree

/-- **ML degree of Brownian motion tree models.** Use a rooted phylogenetic tree with $n\ge 1$
observed leaves and an extra leaf $0$ as root. Edges correspond to the clusters below them,
including the full cluster; internal vertices have degree at least three. For nonnegative edge
lengths the Gaussian covariance $\Sigma_{ij}$ is the total length shared by the paths from $0$
to $i$ and $j$. The ML degree counts distinct invertible complex concentrations $K=\Sigma^{-1}$
critical for $\log\det K-\operatorname{tr}(SK)$ under all complex edge-length variations, for
symmetric data $S$ on a nonempty Zariski open set.

The results attributed to Coons, Cox, Maraj and Nometa are as follows:

* For a star with $n\ge 2$ observed leaves the degree is $2^{n+1}-2(n+1)-1$.
* Trees with the same unrooted topology, up to permuting all leaves including $0$, have the
  same ML degree.
* For complex edge parameters $\theta$, put $p_{ij}=\prod_{e\in i\leadsto j}\theta_e$ for
  distinct leaves. Let $K(\theta)$ have off-diagonal entries $-p_{ij}$ and row sums $p_{0i}$.
  Its image and the invertible Gaussian concentrations have the same Zariski closure.
  With $I$ the set of internal vertices, for all parameters the determinant is

  $$\det K(\theta)=\Big(\prod_e\theta_e\Big)\prod_{v\in I}
  \Big(\sum_{i=0}^n\prod_{e\in v\leadsto i}\theta_e\Big)^{\deg(v)-2}.$$

* On the star ($n\ge 2$), write $T=\sum_{j=0}^n\theta_j$. The determinant is
  $(\prod_j\theta_j)T^{n-1}$. When $T$ and all parameters are nonzero, the score in each
  coordinate $i=0,\ldots,n$ for symmetric complex $S$ is
  $1/\theta_i+(n-1)/T-\sum_{j\ne i}c_{ij}\theta_j$, with $c_{0j}=c_{j0}=s_{jj}$ for
  $j>0$ and $c_{ij}=s_{ii}+s_{jj}-2s_{ij}$ for positive indices.

Source: [J. I. Coons, S. Cox, A. Maraj and I. Nometa, *ML degrees of Brownian motion tree models:
Star trees and root invariance* (Theorems 1.2, 1.3 and 3.5, Corollary 3.6 and Proposition 5.2,
numbering of arXiv:2402.10322)][coons2026ml] (not read; unverified). -/
theorem_wanted mlDegree_and_concentration (n : ℕ) :
    (2 ≤ n → HasMLDegree (star n) (2 ^ (n + 1) - 2 * (n + 1) - 1)) ∧
    (∀ H G : Finset (Finset (Fin n)), IsHierarchy univ H → IsHierarchy univ G →
      SameTopology H G → ∃ d, HasMLDegree H d ∧ HasMLDegree G d) ∧
    (∀ H : Finset (Finset (Fin n)), IsHierarchy univ H →
      IsPathParametrization H ∧
      ∀ θ : H → ℂ, (concentration H θ).det = (∏ e, θ e) *
        ∏ v ∈ internalNodes H,
          (∑ i, ∏ e ∈ rootPath H v ∆ leafPath H i, θ e) ^ ((children H v).card - 1)) ∧
    (2 ≤ n → ∀ θ : Option (Fin n) → ℂ,
      (starConcentration θ).det = (∏ i, θ i) * (∑ i, θ i) ^ (n - 1) ∧
      ((∀ i, θ i ≠ 0) → (∑ i, θ i) ≠ 0 → ∀ S : Mat n, S.IsSymm → ∀ i,
        HasScore S (fun z => starConcentration (Function.update θ i (θ i + z)))
          (1 / θ i + (n - 1 : ℂ) / (∑ j, θ j) - ∑ j ∈ univ.erase i, contrast S i j * θ j)))

end WantedExt.Biology.Phylogenetics.BrownianMotionTree
