/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Domains.Biology.Phylogenetics.TreeChildAsymptoticConstant

/-!
# Asymptotic counts of tree-child networks and normal networks with few reticulations

Fuchs, Huang and Yu prove that, for a fixed number $k$ of reticulation vertices, the numbers of
tree-child and of normal networks with $\ell$ labelled leaves are asymptotic to
$c_k (2/e)^{\ell} \ell^{\ell+2k-1}$ as $\ell \to \infty$, with $c_k = 2^{k-1}\sqrt{2}/k!$. The
statement below counts the networks of
`Domains.Biology.Phylogenetics.FewReticulationNetworkCounts`, which have a root of out-degree $2$.
The constant, its first values and the case $k = 0$ for rooted binary phylogenetic trees are in
`Domains.Biology.Phylogenetics.TreeChildAsymptoticConstant`.

## References

* [M. Fuchs, E.-Y. Huang and G.-R. Yu, *Counting phylogenetic networks with few reticulation
  vertices: a second approach* (Section 1, Theorem 1 and Corollary 2)][fuchs2022second]
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.TreeChildAsymptoticConstantWanted

open Filter Asymptotics
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Domains.Biology.Phylogenetics.TreeChildAsymptoticConstant

/-- **Asymptotic counts of tree-child networks and normal networks with $k$ reticulations.** Fix a
natural number $k$. For a natural number $\ell$, a binary phylogenetic network with $\ell$ leaves
is here a finite acyclic directed graph with no double edges that has a root, of in-degree $0$
and out-degree $2$, from which every vertex can be reached, and whose other vertices are leaves
(in-degree $1$, out-degree $0$), tree vertices (in-degree $1$, out-degree $2$) and reticulation
vertices (in-degree $2$, out-degree $1$), the $\ell$ leaves being labelled bijectively by
$1, \dots, \ell$. Such a network is *tree-child* when every vertex that has a child has a child
that is not a reticulation vertex, and *normal* when it is tree-child and no edge joins two
vertices that a directed path of length at least $2$ also joins. Let $\mathrm{TC}_{\ell,k}$ and
$N_{\ell,k}$ count, up to isomorphisms that fix the root and every label, the tree-child and the
normal networks having $\ell$ leaves and $k$ reticulation vertices. Let
$c_k = 2^{k-1}\sqrt{2}/k!$, where $k!$ is the factorial of $k$, and let $e$ be Euler's number.
Then, as $\ell \to \infty$,
$$\mathrm{TC}_{\ell,k} \sim c_k \Bigl(\frac{2}{e}\Bigr)^{\ell} \ell^{\ell+2k-1}
\qquad\text{and}\qquad
N_{\ell,k} \sim c_k \Bigl(\frac{2}{e}\Bigr)^{\ell} \ell^{\ell+2k-1},$$
where $a_\ell \sim b_\ell$ means that $a_\ell / b_\ell \to 1$.

Source: [M. Fuchs, E.-Y. Huang and G.-R. Yu, *Counting phylogenetic networks with few
reticulation vertices: a second approach* (Theorem 1 and Corollary 2, p. 2)][fuchs2022second],
which states them for networks whose root has in-degree $0$ and out-degree $1$ (Section 1,
item (i), p. 1), and calls a tree-child network normal there when, for every reticulation vertex,
neither of its two parents is an ancestor of the other (Section 1, p. 2). -/
theorem_wanted leafLabelledCount_isEquivalent (k : ℕ) :
    ((fun ℓ : ℕ => (leafLabelledTreeChildCount k ℓ : ℝ)) ~[atTop]
      fun ℓ => treeChildAsymptoticConstant k * (2 / Real.exp 1) ^ ℓ * (ℓ : ℝ) ^ (ℓ + 2 * k - 1)) ∧
    (fun ℓ : ℕ => (leafLabelledNormalCount k ℓ : ℝ)) ~[atTop]
      fun ℓ => treeChildAsymptoticConstant k * (2 / Real.exp 1) ^ ℓ * (ℓ : ℝ) ^ (ℓ + 2 * k - 1)

end WantedExt.Biology.Phylogenetics.TreeChildAsymptoticConstantWanted
