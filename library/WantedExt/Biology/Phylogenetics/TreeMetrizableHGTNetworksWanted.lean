/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeMetrizableHGTNetworks

/-!
# Tree-metrizable HGT networks with many reticulations

Hendriksen and Francis show that HGT networks with many non-trivial transfer arcs can carry tree
metrics. Grafting a tree onto a leaf of a network gives a tree-metrizable network exactly when the
network is tree-metrizable, and there are non-trivial level-2 tree-metrizable networks on any
number $n \ge 4$ of leaves. Caterpillar networks are metrizable on every tree they display, every
tree of height $h > 2$ is carried by a network with $h - 1$ non-trivial transfer arcs, and a
four-leaf network displays all three quartets exactly when some leaf is HGT-connected to both
leaves on the other side of its underlying split. In a level-2 tree-metrizable network, a minimal
support network of a biconnected component that avoids the root and has a non-trivial transfer arc
has a caterpillar underlying tree. The definitions, and the count of the non-trivial transfer arcs
of a caterpillar network, are in `Domains.Biology.Phylogenetics.TreeMetrizableHGTNetworks`.

## References

* [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks*][hendriksen2019treemetrizable]
-/

public section

open Graph
open Domains.Biology.Phylogenetics.TreeMetrizableHGTNetworks

namespace WantedExt.Biology.Phylogenetics.TreeMetrizableHGTNetworksWanted

/-- **Replacement theorem for leaf-grafts of HGT networks.** Let $N$ be an HGT network on $X$, let
$\ell \in X$, let $T$ be a tree on $Y$ (an HGT network without transfer arcs), and let $N'$ be a
leaf-graft of $T$ onto $N$ at the leaf $\ell$, an HGT network on the disjoint union of
$X \setminus \{\ell\}$ and $Y$. Then $N'$ is tree-metrizable if and only if $N$ is.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Theorem 4.3,
p. 9)][hendriksen2019treemetrizable], which is stated there for a tree-metrizable $N$. -/
public theorem_wanted isTreeMetrizable_iff_of_isLeafGraft {X Y V E W F V' E' : Type*}
    [Finite V] [Finite E] [Finite W] [Finite F] [Finite V'] [Finite E']
    (N : HGTNetwork X V E) (T : HGTNetwork Y W F) (hT : T.IsTree) (ℓ : X)
    (N' : HGTNetwork ({x // x ≠ ℓ} ⊕ Y) V' E') (hN' : N.IsLeafGraft T ℓ N') :
    N'.IsTreeMetrizable ↔ N.IsTreeMetrizable

/-- **Non-trivial level-2 tree-metrizable HGT networks on any number of leaves.** For every
$n \ge 4$ there is an HGT network $N$ on the taxa $\{0, 1, \dots, n - 1\}$ such that $N$ is
level-2, that is, every biconnected component of $N$ contains at most two transfer arcs; some
transfer arc of $N$ is non-trivial; $N$ is tree-metrizable; and $N$ is $T$-metrizable for some tree
$T$ (an HGT network on these taxa without transfer arcs) whose splits differ from those of the
underlying tree of $N$: the clusters of $T$ (the nonempty sets of taxa whose leaves descend from
one of its vertices) together with their complements are not the clusters along the tree arcs of
$N$ together with their complements.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Corollary 4.4 and its
proof, p. 11)][hendriksen2019treemetrizable], where level-2 networks are used without a definition.
-/
public theorem_wanted exists_isLevelTwo_isMetrizableOn (n : ℕ) (hn : 4 ≤ n) :
    ∃ (V E : Type) (_ : Finite V) (_ : Finite E) (N : HGTNetwork (Fin n) V E),
      N.IsLevelTwo ∧ (∃ e, N.IsNontrivialTransfer e) ∧ N.IsTreeMetrizable ∧
        ∃ (W F : Type) (_ : Finite W) (_ : Finite F) (T : HGTNetwork (Fin n) W F),
          N.IsMetrizableOn T ∧ T.splits Set.univ ≠ N.splits N.treeArcs

/-- **Caterpillar networks are metrizable on every tree they display.** Let $n > 3$, let $C$ be a
caterpillar network on the taxa $\{0, 1, \dots, n - 1\}$, and let $T$ be a tree on these taxa (an
HGT network without transfer arcs) that $C$ displays. Then $C$ is $T$-metrizable.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Theorem 5.4,
p. 14)][hendriksen2019treemetrizable]. -/
public theorem_wanted IsCaterpillarNetwork.isMetrizableOn_of_displays {n : ℕ} {V E W F : Type*}
    [Finite V] [Finite E] [Finite W] [Finite F] {C : HGTNetwork (Fin n) V E}
    (hC : C.IsCaterpillarNetwork) (T : HGTNetwork (Fin n) W F) (hT : C.Displays T) :
    C.IsMetrizableOn T

/-- **Trees of height at least three are carried by networks with many transfers.** Let $T$ be a
tree on $X$ (an HGT network without transfer arcs) whose height $h$, the largest number of vertices
from which a leaf can be reached along a directed path of positive length, satisfies $h > 2$. Then
some HGT network $N$ on $X$ whose clusters along tree arcs are the clusters of $T$ is
$T$-metrizable and has exactly $h - 1$ non-trivial transfer arcs.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Corollary 5.5,
p. 16)][hendriksen2019treemetrizable]. -/
public theorem_wanted exists_isMetrizableOn_of_two_lt_height {X W F : Type*} [Finite W] [Finite F]
    (T : HGTNetwork X W F) (hT : T.IsTree) (hh : 2 < T.height) :
    ∃ (V E : Type) (_ : Finite V) (_ : Finite E) (N : HGTNetwork X V E),
      N.clusters N.treeArcs = T.clusters Set.univ ∧ N.IsMetrizableOn T ∧
        N.nontrivialCount = T.height - 1

/-- **Four-leaf HGT networks displaying all three quartets.** Let $N$ be an HGT network on the taxa
$\{0, 1, 2, 3\}$, written $x_1, x_2, x_3, x_4$, whose underlying tree has the split
$x_1 x_2 | x_3 x_4$: $\{x_1, x_2\}$ is a cluster along the tree arcs of $N$ or the complement of
one. Call two leaves $x$ and $y$ HGT-connected when some transfer arc joins, in either direction, a
vertex from which only the leaf $x$ descends along tree arcs and a vertex from which only the leaf
$y$ does. Then each of $\{x_1, x_2\}$, $\{x_1, x_3\}$ and $\{x_1, x_4\}$ is a split along some
choice of parents of $N$ if and only if $x_1$ is HGT-connected to $x_3$ and to $x_4$, or $x_2$ is
HGT-connected to $x_3$ and to $x_4$, or $x_3$ is HGT-connected to $x_1$ and to $x_2$, or $x_4$ is
HGT-connected to $x_1$ and to $x_2$.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Theorem 6.2,
p. 18)][hendriksen2019treemetrizable]. -/
public theorem_wanted displays_three_splits_iff {V E : Type*} [Finite V] [Finite E]
    (N : HGTNetwork (Fin 4) V E) (hN : ({0, 1} : Set (Fin 4)) ∈ N.splits N.treeArcs) :
    (∀ A ∈ ({{0, 1}, {0, 2}, {0, 3}} : Set (Set (Fin 4))), ∃ K, N.IsChoice K ∧ A ∈ N.splits K) ↔
      N.HGTConnected {0} {2} ∧ N.HGTConnected {0} {3} ∨
        N.HGTConnected {1} {2} ∧ N.HGTConnected {1} {3} ∨
        N.HGTConnected {2} {0} ∧ N.HGTConnected {2} {1} ∨
        N.HGTConnected {3} {0} ∧ N.HGTConnected {3} {1}

/-- **Biconnected components of level-2 tree-metrizable HGT networks.** Let $N$ be an HGT network
on $X$ that is level-2 (every biconnected component contains at most two transfer arcs) and
tree-metrizable, let $B$ be a biconnected component of $N$, and let $M$ be a minimal support
network of $B$. Then $B$ contains the root of $N$, or no transfer arc of $M$ is non-trivial, or $M$
has a caterpillar underlying tree: exactly one of the clusters along its tree arcs has two
elements.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Theorem 6.5,
p. 19)][hendriksen2019treemetrizable], where level-2 networks are used without a definition. -/
public theorem_wanted IsLevelTwo.root_mem_or_hasCaterpillarUnderlyingTree {X V E : Type*}
    [Finite V] [Finite E] {N : HGTNetwork X V E} (h2 : N.IsLevelTwo) (hN : N.IsTreeMetrizable)
    {B : Graph V E} (hB : N.IsBiconnectedComponent B) {Y W F : Type*} [Finite W] [Finite F]
    {M : HGTNetwork Y W F} (hM : N.IsMinimalSupportNetwork B M) :
    N.root ∈ V(B) ∨ (∀ e, ¬ M.IsNontrivialTransfer e) ∨ M.HasCaterpillarUnderlyingTree

end WantedExt.Biology.Phylogenetics.TreeMetrizableHGTNetworksWanted
