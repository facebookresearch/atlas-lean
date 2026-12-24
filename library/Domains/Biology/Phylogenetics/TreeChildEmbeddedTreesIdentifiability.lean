/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Embedded spanning trees of phylogenetic networks and the recombination–mutation model

Deleting one of the two incoming arcs at every reticulation of a binary phylogenetic network
$N$ on a set $X$ of taxa leaves a rooted spanning tree $T_R$, one for each of the $2^{r(N)}$
arc choices $R$. Francis and Moulton call the trees obtained from these by forgetting the
directions, up to isomorphisms fixing $X$, the embedded spanning trees $S(N)$ of $N$, and
build on them a model of sequence evolution along $N$: a Markov chain moves between the trees
$T_R$ from one site of an alignment to the next, switching the parent of each reticulation with
probability $p$, and each site evolves on its current tree under the symmetric model $M(\mu)$.

## Main definitions

* `IsNetworkOn`: binary phylogenetic networks with leaves labelled by $X$, built on the networks
  of `Domains.Biology.Phylogenetics.FewReticulationNetworkCounts`;
* `ArcChoice`, `spanningTree`: the arc choices $R$ and the trees $T_R$;
* `LabelledIso`, `IsEmbeddedSpanningTree`, `SameEmbeddedSpanningTrees`,
  `embeddedSpanningTreeCount`: isomorphism fixing $X$, membership in $S(N)$, the equality
  $S(N) = S(N')$ and the number $|S(N)|$;
* `IsXTree`, `NetworkIso`: $X$-trees, and isomorphisms of networks fixing $X$;
* `substitutionWeight`, `treeCharacterLaw`: the tree model $M(\mu)$;
* `switchWeight`, `alignmentLaw`: the network model $RM(\mu, p)$ and its alignment weights.

## Main results

* `card_arcChoice`, `embeddedSpanningTreeCount_le`, `one_le_embeddedSpanningTreeCount`:
  there are $2^{r(N)}$ arc choices, and $1 \le |S(N)| \le 2^{r(N)}$;
* `embeddedSpanningTreeCount_eq_of_isTreeChild`: a tree-child network has $2^{r(N)}$ embedded
  spanning trees;
* `isRootedTree_spanningTree`: each $T_R$ is a rooted tree spanning $N$;
* `exists_not_isXTree_of_adj_root`, `isXTree_of_isTreeChild`, `forall_isXTree_iff`: in a
  tree-child network every embedded spanning tree is an $X$-tree exactly when no arc joins the
  root to a reticulation;
* `sameEmbeddedSpanningTrees_of_networkIso`: isomorphic networks have the same embedded
  spanning trees;
* `sum_switchWeight`: the uniform weight $2^{-\omega}$ on arc choices is stationary for the
  switching chain.

The source's characterization of tree-child networks by their embedded spanning trees, and its
identifiability results for alphabets of at least two letters, are stated in
`WantedExt.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiabilityWanted`.

## Implementation notes

The network model is defined here for every network: the source defines it only when the
embedded spanning trees are $2^\omega$ pairwise non-isomorphic $X$-trees, $\omega$ the number of
reticulations, and the statements that need this assume it. An alignment of length $L$ is a list
of $L$ characters $X \to \Sigma$. With a one-letter alphabet there is a single alignment of
each length.

## References

* [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
  probabilistic recombination-mutation model of evolution*][francis2017identifiability]: §2
  (networks, $X$-trees), §3 (embedded spanning trees, Lemma 3.1, Theorems 3.3 and 3.5), §4.1
  (the model $M(\mu)$) and §5 (the model $RM(\mu, p)$).
-/

public section

namespace Domains.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood (outDegree)

variable {X V W α : Type*}

/-! ### Networks on a set of taxa and their embedded spanning trees -/

/-- **A binary phylogenetic network on a set of taxa.** A finite directed graph $G$ with root
$\rho$ and a labelling $\iota : X \to V$ of its vertices such that $G$ is a binary phylogenetic
network with root $\rho$ (acyclic, every vertex reachable from $\rho$, $\rho$ of in-degree $0$
and out-degree $2$, every other vertex a leaf of in-degree $1$ and out-degree $0$, a tree
vertex of in-degree $1$ and out-degree $2$ or a reticulation of in-degree $2$ and out-degree
$1$, and no multiple arcs), $\iota$ is injective, and its image is exactly the set of leaves.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§2.2)][francis2017identifiability],
where for a single taxon the network is a single vertex instead. -/
def IsNetworkOn [Finite V] (G : Digraph V) (ρ : V) (ι : X → V) : Prop :=
  IsNetwork G ρ ∧ Function.Injective ι ∧ ∀ v, outDegree G v = 0 ↔ v ∈ Set.range ι

/-- **Arc choices of a network.** For a finite directed graph $G$, an arc choice $R$ picks, for
every reticulation $v$ of $G$ (a vertex of in-degree $2$), one arc $(u, v)$ of $G$ into $v$,
recorded by its tail $u$; it is the arc that $R$ deletes.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(§3, the sets $R \in \mathcal R_N$)][francis2017identifiability], which defines them for
phylogenetic networks. -/
abbrev ArcChoice [Finite V] (G : Digraph V) : Type _ :=
  (v : {v : V // IsReticulation G v}) → {u : V // G.Adj u v}

noncomputable instance instFintypeArcChoice [Finite V] (G : Digraph V) :
    Fintype (ArcChoice G) :=
  Fintype.ofFinite _

/-- **The tree of an arc choice.** For a finite directed graph $G$ and an arc choice $R$, the
directed graph $T_R$ on the vertices of $G$ whose arcs are the arcs of $G$ other than the arcs
$(R(v), v)$ that $R$ picks at the reticulations $v$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(§3, the trees $T_R$)][francis2017identifiability], which defines them for phylogenetic
networks. -/
def spanningTree [Finite V] (G : Digraph V) (c : ArcChoice G) : Digraph V where
  Adj u w := G.Adj u w ∧ ∀ h : IsReticulation G w, (c ⟨w, h⟩ : V) ≠ u

/-- **Isomorphism fixing the taxa.** Graphs $H$ on $V$ and $H'$ on $W$ with labellings
$\iota : X \to V$ and $\iota' : X \to W$ are isomorphic fixing $X$ when some graph isomorphism
$e$ from $H$ to $H'$ satisfies $e(\iota(x)) = \iota'(x)$ for every $x \in X$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(§2.1 and §3)][francis2017identifiability], which defines it for $X$-forests and for the trees
$T_R$. -/
def LabelledIso (H : SimpleGraph V) (ι : X → V) (H' : SimpleGraph W) (ι' : X → W) : Prop :=
  ∃ e : H ≃g H', ∀ x, e (ι x) = ι' x

/-- **Embedded spanning trees.** For a finite directed graph $G$ with labelling
$\iota : X \to V$, a graph $H$ with labelling $\kappa : X \to W$ is an embedded spanning tree
of $G$ when, for some arc choice $R$, it is isomorphic fixing $X$ to the tree $T_R$ with its
arcs made undirected. The set $S(N)$ of a network $N$ consists of these graphs up to
isomorphism fixing $X$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§3)][francis2017identifiability],
which defines them for phylogenetic networks. -/
def IsEmbeddedSpanningTree [Finite V] (G : Digraph V) (ι : X → V) (H : SimpleGraph W)
    (κ : X → W) : Prop :=
  ∃ c : ArcChoice G, LabelledIso (spanningTree G c).toSimpleGraphInclusive ι H κ

/-- **Equal sets of embedded spanning trees.** Finite directed graphs $G$ and $G'$ with
labellings $\iota$ and $\iota'$ of the same set $X$ have the same embedded spanning trees,
$S(G) = S(G')$, when for every arc choice $R$ of $G$ the undirected tree $T_R$ is an embedded
spanning tree of $G'$, and for every arc choice $R'$ of $G'$ the undirected tree $T'_{R'}$ is
an embedded spanning tree of $G$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§3)][francis2017identifiability],
which defines the sets $S(N)$ for phylogenetic networks. -/
def SameEmbeddedSpanningTrees [Finite V] [Finite W] (G : Digraph V) (ι : X → V)
    (G' : Digraph W) (ι' : X → W) : Prop :=
  (∀ c : ArcChoice G,
      IsEmbeddedSpanningTree G' ι' (spanningTree G c).toSimpleGraphInclusive ι) ∧
    ∀ c' : ArcChoice G',
      IsEmbeddedSpanningTree G ι (spanningTree G' c').toSimpleGraphInclusive ι'

/-- **The number of embedded spanning trees.** For a finite directed graph $G$ with labelling
$\iota : X \to V$, the number $|S(G)|$ of classes of arc choices, two arc choices $R$ and $R'$
being in one class when the undirected trees $T_R$ and $T_{R'}$ are isomorphic fixing $X$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§3)][francis2017identifiability],
which defines $|S(N)|$ for phylogenetic networks. -/
noncomputable def embeddedSpanningTreeCount [Finite V] (G : Digraph V) (ι : X → V) : ℕ :=
  Nat.card (Quot fun c c' : ArcChoice G =>
    LabelledIso (spanningTree G c).toSimpleGraphInclusive ι
      (spanningTree G c').toSimpleGraphInclusive ι)

/-- **$X$-trees.** A graph $H$ on $W$ with labelling $\kappa : X \to W$ is an $X$-tree when
$\kappa$ is injective, $H$ is a tree, the vertices of degree $1$ are exactly the labelled
vertices $\kappa(x)$, and every other vertex has degree $2$ or $3$; a vertex with infinitely many
neighbours counts as having degree $0$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§2.1)][francis2017identifiability]. -/
def IsXTree (H : SimpleGraph W) (κ : X → W) : Prop :=
  Function.Injective κ ∧ H.IsTree ∧
    (∀ w, Nat.card (H.neighborSet w) = 1 ↔ w ∈ Set.range κ) ∧
    ∀ w, w ∉ Set.range κ → Nat.card (H.neighborSet w) = 2 ∨ Nat.card (H.neighborSet w) = 3

/-- **Isomorphism of networks fixing the taxa.** Directed graphs $G$ on $V$ and $G'$ on $W$ with
labellings $\iota : X \to V$ and $\iota' : X \to W$ are isomorphic when some bijection
$e : V \to W$ satisfies: $(u, v)$ is an arc of $G$ exactly when $(e(u), e(v))$ is an arc of
$G'$, and $e(\iota(x)) = \iota'(x)$ for every $x \in X$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§2.2)][francis2017identifiability],
which defines it for phylogenetic networks. -/
def NetworkIso (G : Digraph V) (ι : X → V) (G' : Digraph W) (ι' : X → W) : Prop :=
  ∃ e : V ≃ W, (∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v)) ∧ ∀ x, e (ι x) = ι' x

-- Unfolds the networks on a set of taxa.
theorem isNetworkOn_iff [Finite V] {G : Digraph V} {ρ : V} {ι : X → V} :
    IsNetworkOn G ρ ι ↔
      IsNetwork G ρ ∧ Function.Injective ι ∧ ∀ v, outDegree G v = 0 ↔ v ∈ Set.range ι :=
  Iff.rfl

-- Unfolds the isomorphisms fixing the taxa.
theorem labelledIso_iff {H : SimpleGraph V} {ι : X → V} {H' : SimpleGraph W} {ι' : X → W} :
    LabelledIso H ι H' ι' ↔ ∃ e : H ≃g H', ∀ x, e (ι x) = ι' x :=
  Iff.rfl

-- Unfolds the embedded spanning trees.
theorem isEmbeddedSpanningTree_iff [Finite V] {G : Digraph V} {ι : X → V} {H : SimpleGraph W}
    {κ : X → W} :
    IsEmbeddedSpanningTree G ι H κ ↔
      ∃ c : ArcChoice G, LabelledIso (spanningTree G c).toSimpleGraphInclusive ι H κ :=
  Iff.rfl

-- Unfolds the equality of sets of embedded spanning trees.
theorem sameEmbeddedSpanningTrees_iff [Finite V] [Finite W] {G : Digraph V} {ι : X → V}
    {G' : Digraph W} {ι' : X → W} :
    SameEmbeddedSpanningTrees G ι G' ι' ↔
      (∀ c : ArcChoice G,
          IsEmbeddedSpanningTree G' ι' (spanningTree G c).toSimpleGraphInclusive ι) ∧
        ∀ c' : ArcChoice G',
          IsEmbeddedSpanningTree G ι (spanningTree G' c').toSimpleGraphInclusive ι' :=
  Iff.rfl

-- Unfolds the number of embedded spanning trees.
theorem embeddedSpanningTreeCount_def [Finite V] (G : Digraph V) (ι : X → V) :
    embeddedSpanningTreeCount G ι = Nat.card (Quot fun c c' : ArcChoice G =>
      LabelledIso (spanningTree G c).toSimpleGraphInclusive ι
        (spanningTree G c').toSimpleGraphInclusive ι) := by
  rw [embeddedSpanningTreeCount]

-- Unfolds the $X$-trees.
theorem isXTree_iff {H : SimpleGraph W} {κ : X → W} :
    IsXTree H κ ↔ Function.Injective κ ∧ H.IsTree ∧
      (∀ w, Nat.card (H.neighborSet w) = 1 ↔ w ∈ Set.range κ) ∧
      ∀ w, w ∉ Set.range κ → Nat.card (H.neighborSet w) = 2 ∨ Nat.card (H.neighborSet w) = 3 :=
  Iff.rfl

-- Unfolds the isomorphisms of networks.
theorem networkIso_iff {G : Digraph V} {ι : X → V} {G' : Digraph W} {ι' : X → W} :
    NetworkIso G ι G' ι' ↔
      ∃ e : V ≃ W, (∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v)) ∧ ∀ x, e (ι x) = ι' x :=
  Iff.rfl

/-! ### The tree model and the recombination–mutation model -/

open Classical in
/-- **Substitution weights of the tree model.** For a finite alphabet $\Sigma$ and a real
$\mu$, the weight $K_\mu(a, b)$ of a change from the letter $a$ to the letter $b$ along an arc:
$K_\mu(a, b) = \mu$ for $b \ne a$ and $K_\mu(a, a) = 1 - (|\Sigma| - 1)\mu$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(§4.1, the model $M(\mu)$)][francis2017identifiability], which defines them for a probability
$\mu$. -/
noncomputable def substitutionWeight [Fintype α] (μ : ℝ) (a b : α) : ℝ :=
  if a = b then 1 - ((Fintype.card α : ℝ) - 1) * μ else μ

open Classical in
/-- **Character weights of the tree model.** For a directed graph $T$ on a finite set $V$, a
labelling $\iota : X \to V$, a real $\mu$ and a character $C : X \to \Sigma$ with values in a
finite alphabet $\Sigma$, the sum, over all assignments $s : V \to \Sigma$ of letters to the
vertices with $s(\iota(x)) = C(x)$ for every $x \in X$, of
$|\Sigma|^{-1} \prod_{(u, w)} K_\mu(s(u), s(w))$, the product over the arcs $(u, w)$ of $T$,
$K_\mu$ the substitution weights and $0^{-1}$ read as $0$. On a rooted tree $T$ this is the
weight that the tree model $M(\mu)$ gives the character $C$: a uniform state at the root, and the
weight $K_\mu$ along each arc.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§4.1 and §4.2, the probabilities
$\Pr\{C \mid T, M(\mu)\}$)][francis2017identifiability], which defines them on rooted $X$-trees for
a probability $\mu$. -/
noncomputable def treeCharacterLaw [Fintype V] [Fintype α] (T : Digraph V) (ι : X → V) (μ : ℝ)
    (C : X → α) : ℝ :=
  ∑ s : V → α, if ∀ x, s (ι x) = C x then
    (Fintype.card α : ℝ)⁻¹ *
      ∏ u : V, ∏ w : V, if T.Adj u w then substitutionWeight μ (s u) (s w) else 1
  else 0

open Classical in
/-- **Switching weights of the recombination chain.** For a finite directed graph $G$, a real
$p$ and arc choices $R$ and $R'$, the product over the reticulations $v$ of $G$ of $1 - p$ when
$R(v) = R'(v)$ and of $p$ otherwise: each reticulation keeps its choice with weight $1 - p$ and
switches it with weight $p$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§5.1)][francis2017identifiability],
which uses them for a probability $p$ on networks whose embedded spanning trees are $2^\omega$
pairwise non-isomorphic $X$-trees. -/
noncomputable def switchWeight [Fintype V] (G : Digraph V) (p : ℝ) (c c' : ArcChoice G) : ℝ :=
  ∏ v : {v : V // IsReticulation G v}, if c v = c' v then 1 - p else p

open Classical in
/-- **Alignment weights of the recombination–mutation model.** For a finite directed graph $G$
with $\omega$ reticulations, a labelling $\iota : X \to V$, reals $\mu$ and $p$, a length $L$ and
an alignment $A = (A_1, \dots, A_L)$ of $L$ characters $A_i : X \to \Sigma$, the sum over all
sequences $(R_1, \dots, R_L)$ of arc choices of

$$2^{-\omega} \prod_{i=1}^{L-1} s_p(R_i, R_{i+1}) \prod_{i=1}^{L} P_\mu(A_i \mid T_{R_i}),$$

where $s_p$ is the switching weight and $P_\mu(C \mid T)$ the character weight of the tree
model. For $L \ge 1$ this is the weight of the model: the first arc choice is uniform,
consecutive sites switch the parent of each reticulation independently with weight $p$, and site
$i$ evolves under the tree model on $T_{R_i}$; for $L = 0$ it is $2^{-\omega}$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§5.1 and §5.2, the model
$RM(\mu, p)$ and its distributions
$D(\Sigma^{XL} \mid N, RM(\mu, p))$)][francis2017identifiability], which defines the model for
probabilities $\mu$ and $p$ and networks whose embedded spanning trees are $2^\omega$ pairwise
non-isomorphic $X$-trees. -/
noncomputable def alignmentLaw [Fintype V] [Fintype α] (G : Digraph V) (ι : X → V) (μ p : ℝ)
    (L : ℕ) (A : Fin L → X → α) : ℝ :=
  ∑ c : Fin L → ArcChoice G,
    (1 / 2 : ℝ) ^ reticulationCount G *
      (∏ i : Fin (L - 1),
        switchWeight G p (c ⟨i, by have := i.2; omega⟩) (c ⟨i + 1, by have := i.2; omega⟩)) *
      ∏ i : Fin L, treeCharacterLaw (spanningTree G (c i)) ι μ (A i)

-- The substitution weight of a letter to itself.
theorem substitutionWeight_self [Fintype α] (μ : ℝ) (a : α) :
    substitutionWeight μ a a = 1 - ((Fintype.card α : ℝ) - 1) * μ := by
  simp [substitutionWeight]

-- The substitution weight of a letter to another.
theorem substitutionWeight_of_ne [Fintype α] (μ : ℝ) {a b : α} (h : a ≠ b) :
    substitutionWeight μ a b = μ := by
  simp [substitutionWeight, h]

open Classical in
-- Unfolds the character weights of the tree model.
theorem treeCharacterLaw_def [Fintype V] [Fintype α] (T : Digraph V) (ι : X → V) (μ : ℝ)
    (C : X → α) :
    treeCharacterLaw T ι μ C = ∑ s : V → α, if ∀ x, s (ι x) = C x then
      (Fintype.card α : ℝ)⁻¹ *
        ∏ u : V, ∏ w : V, if T.Adj u w then substitutionWeight μ (s u) (s w) else 1
    else 0 := by
  rw [treeCharacterLaw]

open Classical in
-- Unfolds the switching weights of the recombination chain.
theorem switchWeight_def [Fintype V] (G : Digraph V) (p : ℝ) (c c' : ArcChoice G) :
    switchWeight G p c c' =
      ∏ v : {v : V // IsReticulation G v}, if c v = c' v then 1 - p else p := by
  rw [switchWeight]

open Classical in
-- Unfolds the alignment weights of the recombination–mutation model.
theorem alignmentLaw_def [Fintype V] [Fintype α] (G : Digraph V) (ι : X → V) (μ p : ℝ) (L : ℕ)
    (A : Fin L → X → α) :
    alignmentLaw G ι μ p L A = ∑ c : Fin L → ArcChoice G,
      (1 / 2 : ℝ) ^ reticulationCount G *
        (∏ i : Fin (L - 1),
          switchWeight G p (c ⟨i, by have := i.2; omega⟩) (c ⟨i + 1, by have := i.2; omega⟩)) *
        ∏ i : Fin L, treeCharacterLaw (spanningTree G (c i)) ι μ (A i) := by
  rw [alignmentLaw]

/-! ### Counting arc choices and embedded spanning trees -/

/-- **The number of arc choices.** A finite directed graph with $r$ reticulations (vertices of
in-degree $2$) has exactly $2^r$ arc choices.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(§3, $|\mathcal R_N| = 2^{r(N)}$)][francis2017identifiability], which is stated there for
phylogenetic networks. -/
theorem card_arcChoice [Finite V] (G : Digraph V) :
    Nat.card (ArcChoice G) = 2 ^ reticulationCount G := by
  classical
  have := Fintype.ofFinite V
  change Nat.card ((v : {v : V // IsReticulation G v}) → {u : V // G.Adj u v}) = _
  rw [Nat.card_pi]
  have h2 : ∀ v : {v : V // IsReticulation G v}, Nat.card {u : V // G.Adj u v} = 2 :=
    fun v => v.2
  simp only [h2, Finset.prod_const, Finset.card_univ, reticulationCount,
    Nat.card_eq_fintype_card]

instance instNonemptyArcChoice [Finite V] (G : Digraph V) : Nonempty (ArcChoice G) := by
  refine ⟨fun v => Classical.choice ?_⟩
  have h2 : Nat.card {u : V // G.Adj u v} = 2 := v.2
  exact (Nat.card_pos_iff.mp (by rw [h2]; norm_num)).1

/-- **At most $2^{r}$ embedded spanning trees.** A finite directed graph $G$ with $r$
reticulations and a labelling $\iota$ has at most $2^r$ embedded spanning trees up to
isomorphism fixing the labels: $|S(G)| \le 2^r$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§3)][francis2017identifiability],
which is stated there for phylogenetic networks. -/
theorem embeddedSpanningTreeCount_le [Finite V] (G : Digraph V) (ι : X → V) :
    embeddedSpanningTreeCount G ι ≤ 2 ^ reticulationCount G := by
  rw [← card_arcChoice G]
  unfold embeddedSpanningTreeCount
  exact Nat.card_le_card_of_surjective _ Quot.mk_surjective

/-- **At least one embedded spanning tree.** A finite directed graph $G$ with a labelling
$\iota$ has at least one embedded spanning tree: $1 \le |S(G)|$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§3)][francis2017identifiability],
which is stated there for phylogenetic networks. -/
theorem one_le_embeddedSpanningTreeCount [Finite V] (G : Digraph V) (ι : X → V) :
    1 ≤ embeddedSpanningTreeCount G ι := by
  obtain ⟨c⟩ := instNonemptyArcChoice G
  unfold embeddedSpanningTreeCount
  exact Nat.card_pos_iff.mpr ⟨⟨Quot.mk _ c⟩, inferInstance⟩

/-! ### The trees of arc choices -/

section Trees

variable [Finite V] {G : Digraph V} {ρ : V}

-- Unfolds the arcs of the tree of an arc choice.
theorem spanningTree_adj {c : ArcChoice G} {u w : V} :
    (spanningTree G c).Adj u w ↔ G.Adj u w ∧ ∀ h : IsReticulation G w, (c ⟨w, h⟩ : V) ≠ u :=
  Iff.rfl

private theorem not_adj_root (h : IsNetwork G ρ) (u : V) : ¬ G.Adj u ρ := by
  intro hu
  have h0 : Nat.card {u : V // G.Adj u ρ} = 0 := h.2.2.1
  rw [Nat.card_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact h0.false ⟨u, hu⟩
  · exact not_finite {u : V // G.Adj u ρ}

private theorem existsUnique_parent (h : IsNetwork G ρ) (c : ArcChoice G) {v : V}
    (hv : v ≠ ρ) : ∃! u, (spanningTree G c).Adj u v := by
  rcases h.2.2.2.2 v hv with ⟨h1, -⟩ | ⟨h2, -⟩
  · have hnr : ¬ IsReticulation G v := fun hr => by
      have : inDegree G v = 2 := hr
      omega
    obtain ⟨⟨u, hu⟩, huniq⟩ := Nat.card_eq_one_iff_exists.mp h1
    refine ⟨u, ⟨hu, fun hr => absurd hr hnr⟩, fun u' hu' => ?_⟩
    have := huniq ⟨u', hu'.1⟩
    simpa using this
  · have hr : IsReticulation G v := h2
    have hav : G.Adj (c ⟨v, hr⟩ : V) v := (c ⟨v, hr⟩).2
    have hcard : ({u | G.Adj u v} \ {(c ⟨v, hr⟩ : V)} : Set V).ncard = 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem hav]
      have : ({u | G.Adj u v} : Set V).ncard = 2 := by
        rw [← Nat.card_coe_set_eq]
        exact h2
      omega
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp hcard
    have hbmem : b ∈ ({u | G.Adj u v} \ {(c ⟨v, hr⟩ : V)} : Set V) := by
      rw [hb]
      exact Set.mem_singleton b
    refine ⟨b, ⟨hbmem.1, fun _ hcb => hbmem.2 hcb.symm⟩, fun u hu => ?_⟩
    have hmem : u ∈ ({u | G.Adj u v} \ {(c ⟨v, hr⟩ : V)} : Set V) :=
      ⟨hu.1, fun hua => hu.2 hr hua.symm⟩
    rw [hb] at hmem
    exact hmem

private theorem reflTransGen_spanningTree (h : IsNetwork G ρ) (c : ArcChoice G) (v : V) :
    Relation.ReflTransGen (spanningTree G c).Adj ρ v := by
  have hwf : WellFounded G.Adj := Digraph.isAcyclic_iff_wellFounded.mp h.1
  induction v using hwf.induction with
  | _ v ih =>
    by_cases hv : v = ρ
    · subst hv
      exact Relation.ReflTransGen.refl
    · obtain ⟨u, hu, -⟩ := existsUnique_parent h c hv
      exact (ih u hu.1).tail hu

/-- **The tree of an arc choice is a rooted spanning tree.** For a binary phylogenetic network
$G$ with root $\rho$ and an arc choice $R$, the directed graph $T_R$ is a rooted tree with root
$\rho$ on all the vertices of $G$: it is acyclic, no arc enters $\rho$, every other vertex has
exactly one incoming arc, and every vertex is reachable from $\rho$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§3)][francis2017identifiability]. -/
theorem isRootedTree_spanningTree (h : IsNetwork G ρ) (c : ArcChoice G) :
    (spanningTree G c).IsRootedTree ρ :=
  Digraph.isRootedTree_iff.mpr ⟨fun u hu => not_adj_root h u hu.1,
    fun _ hv => existsUnique_parent h c hv, reflTransGen_spanningTree h c⟩

omit [Finite V] in
private theorem toSimpleGraphInclusive_adj {T : Digraph V} (hT : T.IsAcyclic) {u w : V}
    (huw : T.Adj u w) : T.toSimpleGraphInclusive.Adj u w := by
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, Or.inl huw⟩
  subst e
  exact hT.irrefl u huw

/-- Forgetting the directions of a finite rooted tree gives a tree. -/
private theorem isTree_toSimpleGraphInclusive {T : Digraph V} {r : V} (hT : T.IsRootedTree r) :
    T.toSimpleGraphInclusive.IsTree := by
  classical
  have hasymm : ∀ u w, T.Adj u w → ¬ T.Adj w u := fun u w h1 h2 =>
    hT.1 u (Relation.TransGen.tail (Relation.TransGen.single h1) h2)
  have hadj : ∀ u w, T.Adj u w → T.toSimpleGraphInclusive.Adj u w := fun _ _ =>
    toSimpleGraphInclusive_adj hT.1
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have hreach : ∀ v, T.toSimpleGraphInclusive.Reachable r v := fun v => by
      induction hT.2.2.2 v with
      | refl => exact SimpleGraph.Reachable.refl _
      | tail _ huv ih => exact ih.trans (hadj _ _ huv).reachable
    have : Nonempty V := ⟨r⟩
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  · let f : {p : V × V // T.Adj p.1 p.2} → T.toSimpleGraphInclusive.edgeSet :=
      fun p => ⟨s(p.1.1, p.1.2), hadj _ _ p.2⟩
    have hf : Function.Bijective f := by
      refine ⟨fun p q hpq => ?_, fun e => ?_⟩
      · have hs : s(p.1.1, p.1.2) = s(q.1.1, q.1.2) := congrArg Subtype.val hpq
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext (Prod.ext h1 h2)
        · have hq := q.2
          rw [← h1, ← h2] at hq
          exact absurd hq (hasymm _ _ p.2)
      · obtain ⟨e, he⟩ := e
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive,
            SimpleGraph.fromRel_adj] at he
          rcases he.2 with hab | hba
          · exact ⟨⟨(a, b), hab⟩, rfl⟩
          · exact ⟨⟨(b, a), hba⟩, Subtype.ext Sym2.eq_swap⟩
    let g : {p : V × V // T.Adj p.1 p.2} → {v : V // v ≠ r} :=
      fun p => ⟨p.1.2, fun e => hT.2.1 p.1.1 (e ▸ p.2)⟩
    have hg : Function.Bijective g := by
      refine ⟨fun p q hpq => ?_, fun v => ?_⟩
      · have h2 : p.1.2 = q.1.2 := congrArg Subtype.val hpq
        have hne : p.1.2 ≠ r := (g p).2
        obtain ⟨u, -, hu⟩ := hT.2.2.1 _ hne
        have hq := q.2
        rw [← h2] at hq
        exact Subtype.ext (Prod.ext ((hu _ p.2).trans (hu _ hq).symm) h2)
      · obtain ⟨u, hu, -⟩ := hT.2.2.1 v.1 v.2
        exact ⟨⟨(u, v.1), hu⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_congr (Equiv.ofBijective g hg),
      ← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe r)]

/-- The degree of a vertex after forgetting the directions of an acyclic directed graph: the
number of arcs into it plus the number of arcs out of it. -/
private theorem card_neighborSet {T : Digraph V} (hT : T.IsAcyclic) (w : V) :
    Nat.card (T.toSimpleGraphInclusive.neighborSet w) =
      ({u | T.Adj u w} : Set V).ncard + ({u | T.Adj w u} : Set V).ncard := by
  have hset : T.toSimpleGraphInclusive.neighborSet w = {u | T.Adj u w} ∪ {u | T.Adj w u} := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h | h⟩
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · refine ⟨fun e => ?_, Or.inr h⟩
        subst e
        exact hT.irrefl w h
      · refine ⟨fun e => ?_, Or.inl h⟩
        subst e
        exact hT.irrefl w h
  rw [Nat.card_coe_set_eq, hset, Set.ncard_union_eq]
  rw [Set.disjoint_left]
  intro u h1 h2
  exact hT w (Relation.TransGen.tail (Relation.TransGen.single h2) h1)

private theorem isAcyclic_spanningTree (h : IsNetwork G ρ) (c : ArcChoice G) :
    (spanningTree G c).IsAcyclic :=
  Digraph.isAcyclic_of_le (fun _ _ huw => huw.1) h.1

private theorem ncard_parents_root (h : IsNetwork G ρ) (c : ArcChoice G) :
    ({u | (spanningTree G c).Adj u ρ} : Set V).ncard = 0 := by
  rw [Set.ncard_eq_zero]
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun hu => not_adj_root h u hu.1

private theorem ncard_parents (h : IsNetwork G ρ) (c : ArcChoice G) {v : V} (hv : v ≠ ρ) :
    ({u | (spanningTree G c).Adj u v} : Set V).ncard = 1 := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_parent h c hv
  rw [Set.ncard_eq_one]
  exact ⟨u, Set.ext fun u' => ⟨fun h' => Set.mem_singleton_iff.mpr (huniq u' h'),
    fun h' => (Set.mem_singleton_iff.mp h') ▸ hu⟩⟩

private theorem ncard_children_le (G : Digraph V) (c : ArcChoice G) (w : V) :
    ({u | (spanningTree G c).Adj w u} : Set V).ncard ≤ outDegree G w :=
  Set.ncard_le_ncard (fun _ hu => hu.1)

private theorem card_neighborSet_of_leaf (h : IsNetwork G ρ) (c : ArcChoice G) {w : V}
    (hw : w ≠ ρ) (h0 : outDegree G w = 0) :
    Nat.card ((spanningTree G c).toSimpleGraphInclusive.neighborSet w) = 1 := by
  rw [card_neighborSet (isAcyclic_spanningTree h c), ncard_parents h c hw]
  have := ncard_children_le G c w
  omega

private theorem card_neighborSet_le_three (h : IsNetwork G ρ) (c : ArcChoice G) {w : V}
    (hw : w ≠ ρ) : Nat.card ((spanningTree G c).toSimpleGraphInclusive.neighborSet w) ≤ 3 := by
  rw [card_neighborSet (isAcyclic_spanningTree h c), ncard_parents h c hw]
  have hle := ncard_children_le G c w
  have hout : outDegree G w ≤ 2 := by
    rcases h.2.2.2.2 w hw with ⟨-, h0' | h2'⟩ | ⟨-, h1'⟩ <;> omega
  omega

private theorem two_le_card_neighborSet (h : IsNetwork G ρ) (htc : IsTreeChild G ρ)
    (c : ArcChoice G) {w : V} (hw : w ≠ ρ) (h0 : outDegree G w ≠ 0) :
    2 ≤ Nat.card ((spanningTree G c).toSimpleGraphInclusive.neighborSet w) := by
  rw [card_neighborSet (isAcyclic_spanningTree h c), ncard_parents h c hw]
  obtain ⟨u, hwu, hu⟩ := htc.2 w h0
  have hpos : 0 < ({u | (spanningTree G c).Adj w u} : Set V).ncard :=
    (Set.ncard_pos).mpr ⟨u, hwu, fun hr => absurd hr hu⟩
  omega

end Trees

/-! ### Embedded spanning trees that are $X$-trees -/

/-- **An embedded spanning tree that is not an $X$-tree.** Let $G$ be a binary phylogenetic
network with root $\rho$ and leaves labelled by $X$. If some arc of $G$ joins $\rho$ to a
reticulation, then for some arc choice $R$ the undirected tree $T_R$ is not an $X$-tree.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(Lemma 3.1)][francis2017identifiability], which is stated there for tree-child networks. -/
theorem exists_not_isXTree_of_adj_root [Finite V] {G : Digraph V} {ρ : V} {ι : X → V}
    (hN : IsNetworkOn G ρ ι) {v : V} (hρv : G.Adj ρ v) (hv : IsReticulation G v) :
    ∃ c : ArcChoice G, ¬ IsXTree (spanningTree G c).toSimpleGraphInclusive ι := by
  classical
  obtain ⟨c₀⟩ := instNonemptyArcChoice G
  let c : ArcChoice G := Function.update c₀ ⟨v, hv⟩ ⟨ρ, hρv⟩
  have hc : (c ⟨v, hv⟩ : V) = ρ := by
    simp only [c, Function.update_self]
  refine ⟨c, fun hX => ?_⟩
  have h := hN.1
  have hρ : ρ ∉ Set.range ι := fun hmem => by
    have h0 : outDegree G ρ = 0 := (hN.2.2 ρ).mpr hmem
    have h2 : outDegree G ρ = 2 := h.2.2.2.1
    omega
  have hle : Nat.card ((spanningTree G c).toSimpleGraphInclusive.neighborSet ρ) ≤ 1 := by
    rw [card_neighborSet (isAcyclic_spanningTree h c), ncard_parents_root h c, zero_add]
    have hsub : ({u | (spanningTree G c).Adj ρ u} : Set V) ⊆ {u | G.Adj ρ u} \ {v} := by
      rintro u ⟨hGu, hu⟩
      refine ⟨hGu, ?_⟩
      rintro (rfl : u = v)
      exact hu hv hc
    have h2 : ({u | G.Adj ρ u} : Set V).ncard = 2 := h.2.2.2.1
    calc _ ≤ ({u | G.Adj ρ u} \ {v} : Set V).ncard := Set.ncard_le_ncard hsub
      _ = 1 := by rw [Set.ncard_sdiff_singleton_of_mem hρv, h2]
  by_cases h1 : Nat.card ((spanningTree G c).toSimpleGraphInclusive.neighborSet ρ) = 1
  · exact hρ ((hX.2.2.1 ρ).mp h1)
  · rcases hX.2.2.2 ρ hρ with h2 | h3 <;> omega

/-- **Embedded spanning trees of tree-child networks with no root–reticulation arc are $X$-trees.**
Let $G$ be a tree-child binary phylogenetic network with root $\rho$ and leaves labelled by $X$
(every vertex with a child has a child that is not a reticulation), in which no arc joins $\rho$
to a reticulation. Then for every arc choice $R$ the undirected tree $T_R$ is an $X$-tree.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(Lemma 3.1)][francis2017identifiability]. -/
theorem isXTree_of_isTreeChild [Finite V] {G : Digraph V} {ρ : V} {ι : X → V}
    (hN : IsNetworkOn G ρ ι) (htc : IsTreeChild G ρ)
    (hroot : ∀ v, G.Adj ρ v → ¬ IsReticulation G v) (c : ArcChoice G) :
    IsXTree (spanningTree G c).toSimpleGraphInclusive ι := by
  have h := hN.1
  have hdeg := card_neighborSet (isAcyclic_spanningTree h c)
  have hρ2 : outDegree G ρ = 2 := h.2.2.2.1
  -- the degree of the root is `2`
  have hdegρ : Nat.card ((spanningTree G c).toSimpleGraphInclusive.neighborSet ρ) = 2 := by
    rw [hdeg, ncard_parents_root h c, zero_add]
    have hset : ({u | (spanningTree G c).Adj ρ u} : Set V) = {u | G.Adj ρ u} := by
      ext u
      exact ⟨fun hu => hu.1, fun hu => ⟨hu, fun hr => absurd hr (hroot u hu)⟩⟩
    rw [hset]
    exact hρ2
  -- every vertex other than the root and the leaves has degree `2` or `3`
  have hdegint : ∀ w, w ≠ ρ → outDegree G w ≠ 0 →
      Nat.card ((spanningTree G c).toSimpleGraphInclusive.neighborSet w) = 2 ∨
        Nat.card ((spanningTree G c).toSimpleGraphInclusive.neighborSet w) = 3 := by
    intro w hw h0
    have := two_le_card_neighborSet h htc c hw h0
    have := card_neighborSet_le_three h c hw
    omega
  refine ⟨hN.2.1, isTree_toSimpleGraphInclusive (isRootedTree_spanningTree h c),
    fun w => ?_, fun w hw => ?_⟩
  · rw [← hN.2.2 w]
    by_cases hwρ : w = ρ
    · subst hwρ
      rw [hdegρ, hρ2]
      decide
    · by_cases h0 : outDegree G w = 0
      · simp [card_neighborSet_of_leaf h c hwρ h0, h0]
      · rcases hdegint w hwρ h0 with h2 | h3
        · simp [h2, h0]
        · simp [h3, h0]
  · have h0 : outDegree G w ≠ 0 := fun h0 => hw ((hN.2.2 w).mp h0)
    by_cases hwρ : w = ρ
    · subst hwρ
      exact Or.inl hdegρ
    · exact hdegint w hwρ h0

/-- **Embedded spanning trees of a tree-child network that are $X$-trees.** Let $G$ be a
tree-child binary phylogenetic network with root $\rho$ and leaves labelled by $X$ (every vertex
with a child has a child that is not a reticulation). Then every embedded spanning tree of $G$
is an $X$-tree if and only if no arc of $G$ joins $\rho$ to a reticulation.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(Lemma 3.1)][francis2017identifiability]. -/
theorem forall_isXTree_iff [Finite V] {G : Digraph V} {ρ : V} {ι : X → V}
    (hN : IsNetworkOn G ρ ι) (htc : IsTreeChild G ρ) :
    (∀ c : ArcChoice G, IsXTree (spanningTree G c).toSimpleGraphInclusive ι) ↔
      ∀ v, G.Adj ρ v → ¬ IsReticulation G v := by
  refine ⟨fun hX v hρv hv => ?_, fun hroot c => isXTree_of_isTreeChild hN htc hroot c⟩
  obtain ⟨c, hc⟩ := exists_not_isXTree_of_adj_root hN hρv hv
  exact hc (hX c)

/-! ### Tree-child networks have $2^r$ embedded spanning trees -/

section Count

variable [Finite V] {G : Digraph V} {ρ : V} {ι : X → V}

omit [Finite V] in
/-- In a tree, two distinct neighbours of a vertex `u` are not both one step closer than `u` to a
vertex `r`. -/
private theorem not_both_closer {H : SimpleGraph V} (hH : H.IsTree) {r u a b : V} (hab : a ≠ b)
    (ha : H.Adj a u) (hb : H.Adj b u) (hda : H.dist r a + 1 = H.dist r u)
    (hdb : H.dist r b + 1 = H.dist r u) : False := by
  -- The same argument as the private `IsTree.eq_of_dist_add_one` of
  -- `MathlibExt/Combinatorics/SimpleGraph/TreeDecomposition.lean`.
  obtain ⟨p, hp⟩ := hH.connected.exists_walk_length_eq_dist r a
  obtain ⟨q, hq⟩ := hH.connected.exists_walk_length_eq_dist r b
  have hpp : (p.concat ha).IsPath :=
    (p.concat ha).isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_concat, hp, hda])
  have hqq : (q.concat hb).IsPath :=
    (q.concat hb).isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_concat, hq, hdb])
  obtain ⟨hab', -⟩ := SimpleGraph.Walk.concat_inj
    (congrArg Subtype.val ((hH.isAcyclic.subsingleton_path r u).elim ⟨_, hpp⟩ ⟨_, hqq⟩))
  exact hab hab'

/-- In a finite rooted tree, the distance from the root grows by one along every arc. -/
private theorem dist_root_of_adj {T : Digraph V} {r : V} (hT : T.IsRootedTree r) {u w : V}
    (huw : T.Adj u w) :
    T.toSimpleGraphInclusive.dist r w = T.toSimpleGraphInclusive.dist r u + 1 := by
  have hH := isTree_toSimpleGraphInclusive hT
  revert w
  induction hT.2.2.2 u with
  | refl =>
    intro w hw
    rw [SimpleGraph.dist_self, zero_add, SimpleGraph.dist_eq_one_iff_adj]
    exact toSimpleGraphInclusive_adj hT.1 hw
  | @tail p u _ hpu ih =>
    intro w huw
    have hu := ih hpu
    rcases hH.dist_eq_dist_add_one_of_adj r (toSimpleGraphInclusive_adj hT.1 huw) with h | h
    · exfalso
      have hpw : p ≠ w := by
        rintro rfl
        exact hT.1 u (Relation.TransGen.tail (Relation.TransGen.single huw) hpu)
      exact not_both_closer hH hpw (toSimpleGraphInclusive_adj hT.1 hpu)
        (toSimpleGraphInclusive_adj hT.1 huw).symm hu.symm h.symm
    · exact h

/-- In a finite rooted tree, the arcs are the edges that lead away from the root. -/
private theorem adj_iff_dist {T : Digraph V} {r : V} (hT : T.IsRootedTree r) (u w : V) :
    T.Adj u w ↔ T.toSimpleGraphInclusive.Adj u w ∧
      T.toSimpleGraphInclusive.dist r w = T.toSimpleGraphInclusive.dist r u + 1 := by
  refine ⟨fun h => ⟨toSimpleGraphInclusive_adj hT.1 h, dist_root_of_adj hT h⟩,
    fun ⟨h, hd⟩ => ?_⟩
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h' | h'
  · exact h'
  · have := dist_root_of_adj hT h'
    omega

omit [Finite V] in
/-- In a rooted tree, a child of the root lies below no other child of the root. -/
private theorem not_reflTransGen_child {T : Digraph V} {r t s : V} (hT : T.IsRootedTree r)
    (ht : T.Adj r t) (hs : T.Adj r s) (hts : t ≠ s) : ¬ Relation.ReflTransGen T.Adj t s := by
  intro h
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨q, htq, hqs⟩
  · exact hts rfl
  · have hsr : s ≠ r := fun e => hT.2.1 r (e ▸ hs)
    obtain ⟨p, -, hp⟩ := hT.2.2.1 s hsr
    rw [(hp q hqs).trans (hp r hs).symm] at htq
    rcases Relation.ReflTransGen.cases_tail htq with rfl | ⟨q', -, hq'⟩
    · exact hT.1.irrefl _ ht
    · exact hT.2.1 q' hq'

omit [Finite V] in
/-- In a rooted tree, an arc out of a vertex other than the root stays on one side of a child
`t` of the root: its ends are both below `t` or both not. -/
private theorem reflTransGen_iff_of_adj {T : Digraph V} {r t u w : V} (hT : T.IsRootedTree r)
    (ht : T.Adj r t) (hu : u ≠ r) (huw : T.Adj u w) :
    Relation.ReflTransGen T.Adj t u ↔ Relation.ReflTransGen T.Adj t w := by
  refine ⟨fun h => h.tail huw, fun h => ?_⟩
  have hw : w ≠ r := fun e => hT.2.1 u (e ▸ huw)
  obtain ⟨p, -, hp⟩ := hT.2.2.1 w hw
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨q, htq, hqw⟩
  · exact absurd ((hp u huw).trans (hp r ht).symm) hu
  · rwa [(hp q hqw).trans (hp u huw).symm] at htq

omit [Finite V] in
/-- In a rooted tree, every walk between a vertex below a child `t` of the root and a vertex not
below `t` passes through the root. -/
private theorem mem_support_of_side {T : Digraph V} {r t : V} (hT : T.IsRootedTree r)
    (ht : T.Adj r t) {a b : V} (p : T.toSimpleGraphInclusive.Walk a b)
    (hab : Relation.ReflTransGen T.Adj t a ↔ ¬ Relation.ReflTransGen T.Adj t b) :
    r ∈ p.support := by
  induction p with
  | nil => exact (iff_not_self hab).elim
  | @cons a a' b hadj q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    by_cases ha : a = r
    · exact Or.inl ha.symm
    by_cases ha' : a' = r
    · exact Or.inr (ha' ▸ q.start_mem_support)
    have hside : Relation.ReflTransGen T.Adj t a ↔ Relation.ReflTransGen T.Adj t a' := by
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h | h
      · exact reflTransGen_iff_of_adj hT ht ha h
      · exact (reflTransGen_iff_of_adj hT ht ha' h).symm
    exact Or.inr (ih (hside.symm.trans hab))

omit [Finite V] in
/-- If every walk from `a` to `b` passes through `m`, then `m` lies on a geodesic from `a`
to `b`. -/
private theorem dist_add_dist_le {H : SimpleGraph V} (hH : H.Connected) {a b m : V}
    (hall : ∀ p : H.Walk a b, m ∈ p.support) : H.dist a m + H.dist m b ≤ H.dist a b := by
  classical
  obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist a b
  have hlen := congrArg SimpleGraph.Walk.length (p.take_spec (hall p))
  rw [SimpleGraph.Walk.length_append] at hlen
  rw [← hp, ← hlen]
  exact add_le_add (SimpleGraph.dist_le _) (SimpleGraph.dist_le _)

/-- In a tree-child network every vertex reaches a leaf along arcs into vertices that are not
reticulations. -/
private theorem exists_treePath (hN : IsNetworkOn G ρ ι) (htc : IsTreeChild G ρ) (v : V) :
    ∃ x, Relation.ReflTransGen (fun a b => G.Adj a b ∧ ¬ IsReticulation G b) v (ι x) := by
  have hacyc : ({ Adj := fun a b => G.Adj b a } : Digraph V).IsAcyclic := fun v hv =>
    hN.1.1 v ((Relation.transGen_swap (r := G.Adj)).mp hv)
  have hwf : WellFounded fun a b : V => G.Adj b a := Digraph.isAcyclic_iff_wellFounded.mp hacyc
  induction v using hwf.induction with
  | _ v ih =>
    by_cases h0 : outDegree G v = 0
    · obtain ⟨x, rfl⟩ := (hN.2.2 v).mp h0
      exact ⟨x, .refl⟩
    · obtain ⟨w, hvw, hw⟩ := htc.2 v h0
      obtain ⟨x, hx⟩ := ih w hvw
      exact ⟨x, .head ⟨hvw, hw⟩ hx⟩

private theorem spanningTree_adj_of_not {c : ArcChoice G} {u w : V} (huw : G.Adj u w)
    (hw : ¬ IsReticulation G w) : (spanningTree G c).Adj u w :=
  ⟨huw, fun hr => absurd hr hw⟩

private theorem reflTransGen_spanningTree_of_treeArcs {c : ArcChoice G} {a b : V}
    (hab : Relation.ReflTransGen (fun a b => G.Adj a b ∧ ¬ IsReticulation G b) a b) :
    Relation.ReflTransGen (spanningTree G c).Adj a b := by
  induction hab with
  | refl => exact .refl
  | tail _ huw ih => exact ih.tail (spanningTree_adj_of_not huw.1 huw.2)

/-- Along arcs that two trees share, the distances from the root agree. -/
private theorem dist_eq_of_reflTransGen (h : IsNetwork G ρ) {c c' : ArcChoice G} {b : V}
    (hb : Relation.ReflTransGen
      (fun u w => (spanningTree G c).Adj u w ∧ (spanningTree G c').Adj u w) ρ b) :
    (spanningTree G c).toSimpleGraphInclusive.dist ρ b =
      (spanningTree G c').toSimpleGraphInclusive.dist ρ b := by
  induction hb with
  | refl => rw [SimpleGraph.dist_self, SimpleGraph.dist_self]
  | tail _ huw ih =>
    rw [dist_root_of_adj (isRootedTree_spanningTree h c) huw.1,
      dist_root_of_adj (isRootedTree_spanningTree h c') huw.2, ih]

/-- An isomorphism fixing the taxa between two embedded spanning trees of a tree-child network
fixes the root. -/
private theorem iso_apply_root (hN : IsNetworkOn G ρ ι) (htc : IsTreeChild G ρ)
    {c c' : ArcChoice G}
    (φ : (spanningTree G c).toSimpleGraphInclusive ≃g (spanningTree G c').toSimpleGraphInclusive)
    (hφ : ∀ x, φ (ι x) = ι x) : φ ρ = ρ := by
  have h := hN.1
  have hρ2 : outDegree G ρ = 2 := h.2.2.2.1
  have hρX : ρ ∉ Set.range ι := fun hm => by
    have := (hN.2.2 ρ).mpr hm
    omega
  have hdeg2 : ∀ (d : ArcChoice G) (w : V), w ≠ ρ → w ∉ Set.range ι →
      2 ≤ Nat.card ((spanningTree G d).toSimpleGraphInclusive.neighborSet w) :=
    fun d w hw hwX => two_le_card_neighborSet h htc d hw fun h0 => hwX ((hN.2.2 w).mp h0)
  -- the root has degree `1`, or keeps both of its arcs
  have hroot : ∀ d : ArcChoice G,
      Nat.card ((spanningTree G d).toSimpleGraphInclusive.neighborSet ρ) = 1 ∨
        ({u | (spanningTree G d).Adj ρ u} : Set V) = {u | G.Adj ρ u} := by
    intro d
    rw [card_neighborSet (isAcyclic_spanningTree h d), ncard_parents_root h d, zero_add]
    have hle := ncard_children_le G d ρ
    obtain ⟨u, hρu, hu⟩ := htc.2 ρ (by omega)
    have hpos : 0 < ({u | (spanningTree G d).Adj ρ u} : Set V).ncard :=
      (Set.ncard_pos).mpr ⟨u, spanningTree_adj_of_not hρu hu⟩
    by_cases h1 : ({u | (spanningTree G d).Adj ρ u} : Set V).ncard = 1
    · exact Or.inl h1
    · refine Or.inr (Set.eq_of_subset_of_ncard_le (fun u hu => hu.1) ?_)
      change outDegree G ρ ≤ _
      omega
  have hnotX : ∀ v, v ∉ Set.range ι → φ v ∉ Set.range ι := by
    rintro v hv ⟨x, hx⟩
    exact hv ⟨x, φ.injective ((hφ x).trans hx)⟩
  have hnotX' : ∀ v, v ∉ Set.range ι → φ.symm v ∉ Set.range ι := by
    rintro v hv ⟨x, hx⟩
    exact hv ⟨x, by rw [← hφ x, hx, φ.apply_symm_apply]⟩
  by_contra hne
  rcases hroot c with h1 | hc
  · have h1' := Nat.card_congr (φ.mapNeighborSet ρ)
    have := hdeg2 c' (φ ρ) hne (hnotX ρ hρX)
    omega
  have hdegc : Nat.card ((spanningTree G c).toSimpleGraphInclusive.neighborSet ρ) = 2 := by
    rw [card_neighborSet (isAcyclic_spanningTree h c), ncard_parents_root h c, zero_add, hc]
    exact hρ2
  rcases hroot c' with h1 | hc'
  · have hv := Nat.card_congr (φ.mapNeighborSet (φ.symm ρ))
    rw [φ.apply_symm_apply, h1] at hv
    by_cases hvρ : φ.symm ρ = ρ
    · rw [hvρ] at hv
      omega
    · have := hdeg2 c (φ.symm ρ) hvρ (hnotX' ρ hρX)
      omega
  -- both trees keep both arcs out of the root
  obtain ⟨t, s, hts, hset⟩ :=
    Set.ncard_eq_two.mp (show ({u | G.Adj ρ u} : Set V).ncard = 2 from hρ2)
  have hmem : ∀ (d : ArcChoice G), ({u | (spanningTree G d).Adj ρ u} : Set V) = {u | G.Adj ρ u} →
      (spanningTree G d).Adj ρ t ∧ (spanningTree G d).Adj ρ s := by
    intro d hd
    have ht : t ∈ ({u | (spanningTree G d).Adj ρ u} : Set V) := by
      rw [hd, hset]
      exact Set.mem_insert t {s}
    have hs : s ∈ ({u | (spanningTree G d).Adj ρ u} : Set V) := by
      rw [hd, hset]
      exact Set.mem_insert_of_mem t rfl
    exact ⟨ht, hs⟩
  obtain ⟨hct, hcs⟩ := hmem c hc
  obtain ⟨hc't, hc's⟩ := hmem c' hc'
  obtain ⟨x₁, hx₁⟩ := exists_treePath hN htc t
  obtain ⟨x₂, hx₂⟩ := exists_treePath hN htc s
  have hK : ∀ {a b : V}, Relation.ReflTransGen (fun a b => G.Adj a b ∧ ¬ IsReticulation G b) a b →
      Relation.ReflTransGen
        (fun u w => (spanningTree G c).Adj u w ∧ (spanningTree G c').Adj u w) a b :=
    fun hab => by
      induction hab with
      | refl => exact .refl
      | tail _ huw ih =>
        exact ih.tail ⟨spanningTree_adj_of_not huw.1 huw.2, spanningTree_adj_of_not huw.1 huw.2⟩
  have hd₁ := dist_eq_of_reflTransGen h (Relation.ReflTransGen.head ⟨hct, hc't⟩ (hK hx₁))
  have hd₂ := dist_eq_of_reflTransGen h (Relation.ReflTransGen.head ⟨hcs, hc's⟩ (hK hx₂))
  have hφd : ∀ x, (spanningTree G c').toSimpleGraphInclusive.dist (φ ρ) (ι x) =
      (spanningTree G c).toSimpleGraphInclusive.dist ρ (ι x) := fun x => by
    have := φ.dist_eq ρ (ι x)
    rwa [hφ x] at this
  have hT' := isRootedTree_spanningTree h c'
  have hH' := isTree_toSimpleGraphInclusive hT'
  have hside₁ : Relation.ReflTransGen (spanningTree G c').Adj t (ι x₁) :=
    reflTransGen_spanningTree_of_treeArcs hx₁
  have hside₂ : ¬ Relation.ReflTransGen (spanningTree G c').Adj t (ι x₂) := by
    intro h2
    have hs2 : Relation.ReflTransGen (spanningTree G c').Adj s (ι x₂) :=
      reflTransGen_spanningTree_of_treeArcs hx₂
    -- parents are unique, so two vertices above a common vertex are comparable
    have hU : Relator.RightUnique (Function.swap (spanningTree G c').Adj) :=
      fun a b b' hb hb' => by
        have ha : a ≠ ρ := fun e => hT'.2.1 b (e ▸ hb)
        obtain ⟨q, -, hq⟩ := hT'.2.2.1 a ha
        exact (hq b hb).trans (hq b' hb').symm
    rcases Relation.ReflTransGen.total_of_right_unique hU (Relation.reflTransGen_swap.mpr h2)
        (Relation.reflTransGen_swap.mpr hs2) with hst' | hts'
    · exact not_reflTransGen_child hT' hc's hc't hts.symm (Relation.reflTransGen_swap.mp hst')
    · exact not_reflTransGen_child hT' hc't hc's hts (Relation.reflTransGen_swap.mp hts')
  have hpos : 0 < (spanningTree G c').toSimpleGraphInclusive.dist (φ ρ) ρ :=
    hH'.connected.pos_dist_of_ne hne
  by_cases hm : Relation.ReflTransGen (spanningTree G c').Adj t (φ ρ)
  · have := dist_add_dist_le hH'.connected fun p =>
      mem_support_of_side hT' hc't (b := ι x₂) p (iff_of_true hm hside₂)
    rw [hφd x₂, hd₂] at this
    omega
  · have := dist_add_dist_le hH'.connected fun p =>
      mem_support_of_side hT' hc't (b := ι x₁) p (iff_of_false hm (not_not.mpr hside₁))
    rw [hφd x₁, hd₁] at this
    omega

/-- An isomorphism fixing the taxa between two embedded spanning trees of a tree-child network
carries the arcs of the first tree to arcs of the second. -/
private theorem iso_adj (hN : IsNetworkOn G ρ ι) (htc : IsTreeChild G ρ) {c c' : ArcChoice G}
    (φ : (spanningTree G c).toSimpleGraphInclusive ≃g (spanningTree G c').toSimpleGraphInclusive)
    (hφ : ∀ x, φ (ι x) = ι x) {u w : V} (huw : (spanningTree G c).Adj u w) :
    (spanningTree G c').Adj (φ u) (φ w) := by
  have hρ := iso_apply_root hN htc φ hφ
  rw [adj_iff_dist (isRootedTree_spanningTree hN.1 c)] at huw
  rw [adj_iff_dist (isRootedTree_spanningTree hN.1 c'), φ.map_adj_iff, ← hρ, φ.dist_eq,
    φ.dist_eq]
  exact huw

/-- An isomorphism fixing the taxa between two embedded spanning trees of a tree-child network
fixes every vertex. -/
private theorem iso_apply (hN : IsNetworkOn G ρ ι) (htc : IsTreeChild G ρ) {c c' : ArcChoice G}
    (φ : (spanningTree G c).toSimpleGraphInclusive ≃g (spanningTree G c').toSimpleGraphInclusive)
    (hφ : ∀ x, φ (ι x) = ι x) (v : V) : φ v = v := by
  have hT' := isRootedTree_spanningTree hN.1 c'
  obtain ⟨x, hx⟩ := exists_treePath hN htc v
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => exact hφ x
  | @head a a' hab _ ih =>
    have h1 : (spanningTree G c').Adj (φ a) a' := by
      rw [← ih]
      exact iso_adj hN htc φ hφ (spanningTree_adj_of_not hab.1 hab.2)
    have h2 : (spanningTree G c').Adj a a' := spanningTree_adj_of_not hab.1 hab.2
    have ha' : a' ≠ ρ := fun e => hT'.2.1 a (e ▸ h2)
    obtain ⟨p, -, hp⟩ := hT'.2.2.1 a' ha'
    exact (hp _ h1).trans (hp _ h2).symm

private theorem eq_of_labelledIso (hN : IsNetworkOn G ρ ι) (htc : IsTreeChild G ρ)
    {c c' : ArcChoice G}
    (h : LabelledIso (spanningTree G c).toSimpleGraphInclusive ι
      (spanningTree G c').toSimpleGraphInclusive ι) : c = c' := by
  obtain ⟨φ, hφ⟩ := h
  funext w
  apply Subtype.ext
  by_contra hne
  have hc : (spanningTree G c).Adj (c' w : V) w := ⟨(c' w).2, fun _ => hne⟩
  have hc' := iso_adj hN htc φ hφ hc
  rw [iso_apply hN htc φ hφ, iso_apply hN htc φ hφ] at hc'
  exact hc'.2 w.2 rfl

/-- **A tree-child network has $2^{r}$ embedded spanning trees.** Let $G$ be a tree-child binary
phylogenetic network with leaves labelled by $X$ (every vertex with a child has a child that is
not a reticulation) and $r$ reticulations. Then the $2^r$ arc choices give pairwise
non-isomorphic embedded spanning trees: $|S(G)| = 2^r$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(Theorem 3.3)][francis2017identifiability]. -/
theorem embeddedSpanningTreeCount_eq_of_isTreeChild (hN : IsNetworkOn G ρ ι)
    (htc : IsTreeChild G ρ) : embeddedSpanningTreeCount G ι = 2 ^ reticulationCount G := by
  rw [← card_arcChoice G]
  unfold embeddedSpanningTreeCount
  have heq : ∀ a b : ArcChoice G, Relation.EqvGen (fun c c' : ArcChoice G =>
      LabelledIso (spanningTree G c).toSimpleGraphInclusive ι
        (spanningTree G c').toSimpleGraphInclusive ι) a b → a = b := by
    intro a b hab
    induction hab with
    | rel x y hxy => exact eq_of_labelledIso hN htc hxy
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (Nat.card_congr (Equiv.ofBijective (Quot.mk _)
    ⟨fun a b hab => heq a b (Quot.eqvGen_exact hab), Quot.mk_surjective⟩)).symm

end Count

/-! ### Isomorphic networks -/

section Iso

variable [Finite V] [Finite W] {G : Digraph V} {ι : X → V} {G' : Digraph W} {ι' : X → W}

private theorem isReticulation_iff_of_iso {e : V ≃ W} (he : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v))
    (v : V) : IsReticulation G v ↔ IsReticulation G' (e v) := by
  unfold IsReticulation inDegree
  rw [Nat.card_congr (e.subtypeEquiv (q := fun w => G'.Adj w (e v)) fun u => he u v)]

private theorem isEmbeddedSpanningTree_of_iso (e : V ≃ W)
    (he : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v)) (hι : ∀ x, e (ι x) = ι' x) (c : ArcChoice G) :
    IsEmbeddedSpanningTree G' ι' (spanningTree G c).toSimpleGraphInclusive ι := by
  have hr : ∀ w', IsReticulation G' w' → IsReticulation G (e.symm w') := fun w' h => by
    rw [isReticulation_iff_of_iso he, e.apply_symm_apply]
    exact h
  let c' : ArcChoice G' := fun w' => ⟨e (c ⟨e.symm w'.1, hr w'.1 w'.2⟩ : V), by
    have := (he _ _).mp (c ⟨e.symm w'.1, hr w'.1 w'.2⟩).2
    rwa [e.apply_symm_apply] at this⟩
  have hc' : ∀ w (h' : IsReticulation G' (e w)) (h : IsReticulation G w),
      (c' ⟨e w, h'⟩ : W) = e (c ⟨w, h⟩ : V) := fun w h' h =>
    congrArg (fun x : {v : V // IsReticulation G v} => e (c x : V))
      (Subtype.ext (e.symm_apply_apply w))
  have hT : ∀ u w, (spanningTree G' c').Adj (e u) (e w) ↔ (spanningTree G c).Adj u w := by
    intro u w
    rw [spanningTree_adj, spanningTree_adj, ← he]
    refine and_congr_right fun _ => ⟨fun h hrw => ?_, fun h hrw' => ?_⟩
    · have := h ((isReticulation_iff_of_iso he w).mp hrw)
      rw [hc' w _ hrw] at this
      exact fun hcu => this (by rw [hcu])
    · rw [hc' w hrw' ((isReticulation_iff_of_iso he w).mpr hrw')]
      exact fun hcu => h _ (e.injective hcu)
  let f : (spanningTree G c).toSimpleGraphInclusive ≃g
      (spanningTree G' c').toSimpleGraphInclusive :=
    ⟨e, fun {u w} => by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq,
        EmbeddingLike.apply_eq_iff_eq, hT]⟩
  exact ⟨c', f.symm, fun x => by
    rw [← hι x]
    exact f.symm_apply_apply (ι x)⟩

/-- **Isomorphic networks have the same embedded spanning trees.** If finite directed graphs $G$
and $G'$ with labellings $\iota$ and $\iota'$ of the same set $X$ are isomorphic by a bijection of
their vertices that carries arcs to arcs in both directions and fixes $X$, then they have the
same embedded spanning trees: $S(G) = S(G')$.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution*
(Theorem 3.5, its easy direction)][francis2017identifiability], which is stated there for
tree-child networks. -/
theorem sameEmbeddedSpanningTrees_of_networkIso (h : NetworkIso G ι G' ι') :
    SameEmbeddedSpanningTrees G ι G' ι' := by
  obtain ⟨e, he, hι⟩ := h
  refine ⟨isEmbeddedSpanningTree_of_iso e he hι, isEmbeddedSpanningTree_of_iso e.symm ?_ ?_⟩
  · intro u v
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  · intro x
    rw [← hι x, e.symm_apply_apply]

end Iso

/-! ### The recombination chain -/

/-- **The uniform weight on arc choices is stationary.** For a finite directed graph $G$ with
$\omega$ reticulations, a real $p$ and an arc choice $R'$, one step of the switching chain keeps
the uniform weight $2^{-\omega}$ on arc choices: $\sum_R 2^{-\omega} s_p(R, R') = 2^{-\omega}$,
the sum over all arc choices $R$ and $s_p$ the switching weight.

Source: [A. Francis and V. Moulton, *Identifiability of tree-child phylogenetic networks under a
probabilistic recombination-mutation model of evolution* (§5.1)][francis2017identifiability],
which is stated there for a probability $p$ on networks whose embedded spanning trees are
$2^\omega$ pairwise non-isomorphic $X$-trees. -/
theorem sum_switchWeight [Fintype V] (G : Digraph V) (p : ℝ) (c' : ArcChoice G) :
    ∑ c : ArcChoice G, (1 / 2 : ℝ) ^ reticulationCount G * switchWeight G p c c' =
      (1 / 2 : ℝ) ^ reticulationCount G := by
  classical
  rw [← Finset.mul_sum]
  suffices h : ∑ c : ArcChoice G, switchWeight G p c c' = 1 by rw [h, mul_one]
  have hv : ∀ v : {v : V // IsReticulation G v},
      ∑ u : {u : V // G.Adj u v}, (if u = c' v then 1 - p else p) = 1 := by
    intro v
    have h2 : Fintype.card {u : V // G.Adj u v} = 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact v.2
    have hsplit : ∀ u : {u : V // G.Adj u v},
        (if u = c' v then 1 - p else p) = p + if u = c' v then 1 - 2 * p else 0 := by
      intro u
      split_ifs <;> ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, h2,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hprod : ∏ v : {v : V // IsReticulation G v},
      ∑ u : {u : V // G.Adj u v}, (if u = c' v then 1 - p else p) = 1 := by
    simp [hv]
  rw [Fintype.prod_sum] at hprod
  convert hprod using 2 with c
  all_goals first
    | (ext; simp)
    | rw [switchWeight]

end Domains.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability
