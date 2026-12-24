/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import Mathlib.Tactic.Linarith

/-!
# Weighted SCJ labelings: decomposition over components and the case `α = 0`

Following N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve, *The SCJ
small parsimony problem for weighted gene adjacencies (Extended version)*, arXiv:1603.08819v2
(2016), Sections 2 and 3, this file sets up the weighted Single-Cut-or-Join (SCJ) labeling
problem, proves that its optimal labelings split over the components of the global adjacency
graph (Lemma 1 of the source), and shows that for `α = 0` its objective is the total SCJ
distance along the branches.

## Model

Marker `i : Fin N` has the two extremities `(i, false)` and `(i, true)`, and adjacencies are the
unordered pairs `s(x, y)` of extremities, the encoding of
`Domains.Biology.ComputationalBiology.ScaffoldingCount`. A finite set of adjacencies is consistent
(`IsConsistent`) when no extremity lies in two of them. An instance (`Instance`) gives every node
a parent (none at a root), a finite set `adj v` of adjacencies, the genome of a leaf and the
candidate adjacencies of an internal node, and a weight `weight v a` for every node and
adjacency; the leaves are the nodes that are no node's parent. A labeling
(`Instance.IsLabeling`) keeps the genome at every leaf and chooses a consistent set of candidates
at every internal node, and `Instance.objective α` is the source's criterion `D(λ, T)`.

The global adjacency graph (`Instance.adjacencyGraph`) joins two extremities when they form a
candidate adjacency of some internal node, and `Instance.restrict K` keeps, at every node, only
the adjacencies whose two extremities lie in the connected component `K`.

Instances on finite data (`RawInstance`) number their nodes `0, 1, …`; well-formed data
(`RawInstance.WellFormed`) have the root `0`, every other node after its parent, weights in
`[0, 1]` and consistent genomes at the leaves. `weightedSCJDec α` is the decision version of the
problem over the canonical bitstring encoding.

## Main results

* `Instance.exists_optimal_equiv_pi`: restricting a labeling to the components of the global
  adjacency graph is a bijection from the optimal labelings onto the families of optimal
  labelings of the restricted instances.
* `Instance.objective_zero`: for `α = 0`, `D(λ, T)` is the sum over the branches of the SCJ
  distance `|λ(u) \ λ(v)| + |λ(v) \ λ(u)|`.
* `weightedSCJDec_bitEncode`: the decision problem on encoded instances.

## Implementation notes

The parent map of an instance need not describe a tree, and the weights and `α` are arbitrary
real numbers: the decomposition and the case `α = 0` hold in that generality. The source works
with a rooted tree, weights in `[0, 1]` and `α ∈ [0, 1]`; `RawInstance.WellFormed` imposes the
tree and the weights in `[0, 1]` on finite data.

## References

* [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
  *The SCJ small parsimony problem for weighted gene adjacencies
  (Extended version)*][luhmann2016scj]
-/

public section

namespace Domains.Biology.Phylogenetics.WeightedSCJParsimony

open Finset

variable {N : ℕ} {V : Type*}

/-- **Consistent sets of adjacencies.** For $N$ markers, marker $i$ having the two extremities
$(i, \mathrm{false})$ and $(i, \mathrm{true})$, a finite set $A$ of adjacencies (unordered pairs
$\{x, y\}$ of extremities) is consistent when no extremity lies in two of its adjacencies: if
$\{x, y\} \in A$ and $\{x, z\} \in A$, then $y = z$.

Source: [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§2.1, p. 2)][luhmann2016scj]. -/
def IsConsistent (A : Finset (Sym2 (Fin N × Bool))) : Prop :=
  ∀ x y z, s(x, y) ∈ A → s(x, z) ∈ A → y = z

-- Unfolds `IsConsistent`.
theorem isConsistent_iff {A : Finset (Sym2 (Fin N × Bool))} :
    IsConsistent A ↔ ∀ x y z, s(x, y) ∈ A → s(x, z) ∈ A → y = z := by
  rw [IsConsistent]

private theorem IsConsistent.subset {A B : Finset (Sym2 (Fin N × Bool))} (hB : IsConsistent B)
    (h : A ⊆ B) : IsConsistent A :=
  fun x y z hy hz => hB x y z (h hy) (h hz)

/-- **Instances of the weighted SCJ labeling problem.** For $N$ markers, marker $i$ having the
two extremities $(i, \mathrm{false})$ and $(i, \mathrm{true})$, an instance on a set $V$ of nodes
gives every node $v$ an optional parent $\mathrm{parent}(v)$ (none at a root), a finite set
$\mathrm{adj}(v)$ of adjacencies (unordered pairs of extremities) and a real weight $w_{v,a}$ for
every adjacency $a$. The leaves are the nodes that are no node's parent; at a leaf $v$,
$\mathrm{adj}(v)$ is its genome, and at any other node it is the set of candidate ancestral
adjacencies of $v$. The sets $\mathrm{adj}(v)$ may contain any unordered pairs of extremities,
pairs $\{x, x\}$ and pairs of the two extremities of one marker included.

Source: introduced here, for the instances of the weighted SCJ labeling problem of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§2.3 and Definition 2, pp. 2–3; §3.1, p. 3)][luhmann2016scj], which are stated there for a rooted
tree whose leaves carry consistent sets of adjacencies, every internal node carrying an adjacency
graph of candidate adjacencies with weights $w_{v,a} \in [0, 1]$. -/
structure Instance (N : ℕ) (V : Type*) where
  /-- The parent of each node, `none` at a root. -/
  parent : V → Option V
  /-- The genome of a leaf, and the candidate adjacencies of any other node. -/
  adj : V → Finset (Sym2 (Fin N × Bool))
  /-- The weight $w_{v,a}$ of the adjacency $a$ at the node $v$. -/
  weight : V → Sym2 (Fin N × Bool) → ℝ

namespace Instance

variable (I : Instance N V)

/-- **Leaves of a weighted SCJ instance.** A node $v$ of an instance is a leaf when it is the
parent of no node.

Source: introduced here, for the leaves of the tree $T$ of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(Definition 2, p. 3)][luhmann2016scj]. -/
def IsLeaf (v : V) : Prop :=
  ∀ u, I.parent u ≠ some v

/-- **Labelings of a weighted SCJ instance.** A map $\lambda$ from the nodes of an instance to
finite sets of adjacencies is a labeling when $\lambda(v) = \mathrm{adj}(v)$, the genome, at every
leaf $v$, and $\lambda(v) \subseteq \mathrm{adj}(v)$ is a consistent set of candidate adjacencies,
no extremity lying in two adjacencies of $\lambda(v)$, at every other node $v$.

Source: [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(Definition 2, p. 3; §3.3, p. 4)][luhmann2016scj]. -/
def IsLabeling (lab : V → Finset (Sym2 (Fin N × Bool))) : Prop :=
  ∀ v, (I.IsLeaf v → lab v = I.adj v) ∧ (¬ I.IsLeaf v → lab v ⊆ I.adj v ∧ IsConsistent (lab v))

/-- **Adjacencies of a weighted SCJ instance.** For an instance with finitely many nodes, the
finite set $A = \bigcup_v \mathrm{adj}(v)$ of the adjacencies that belong to the genome of a leaf
or are candidates at another node.

Source: introduced here, for the set $A$ of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§2.2, p. 2)][luhmann2016scj], which is defined there as the set of the adjacencies of the
leaves' genomes, assumed there to contain every ancestral adjacency. -/
def adjacencies [Fintype V] : Finset (Sym2 (Fin N × Bool)) :=
  univ.biUnion I.adj

/-- **Weighted SCJ objective.** For an instance with finitely many nodes, a real number $\alpha$
and a map $\lambda$ from the nodes to finite sets of adjacencies,

$$D(\lambda) = \sum_{v} \sum_{a \in A}
  \bigl(\alpha (1 - p_{v,a}) w_{v,a} + (1 - \alpha) c_{v,a}\bigr),$$

where $v$ runs over the nodes, $A = \bigcup_v \mathrm{adj}(v)$ is the set of the adjacencies of
the instance, $w_{v,a}$ is the weight of $a$ at $v$, $p_{v,a}$ is $1$ if $a \in \lambda(v)$ and
$0$ otherwise, and $c_{v,a}$ is $1$ if $v$ has a parent $u$ and exactly one of $\lambda(u)$ and
$\lambda(v)$ contains $a$ (the adjacency $a$ is gained or lost on the branch from $u$ to $v$), and
$0$ otherwise.

Source: [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§2.3 and Definition 2, pp. 2–3)][luhmann2016scj], which writes it $D(\lambda, T)$ for the tree
$T$ of the instance and states it for $\alpha \in [0, 1]$ and weights in $[0, 1]$, with $A$ the
set of the adjacencies of the leaves' genomes, assumed there to contain every ancestral adjacency
(§2.2, p. 2). -/
noncomputable def objective [Fintype V] (α : ℝ) (lab : V → Finset (Sym2 (Fin N × Bool))) : ℝ :=
  ∑ v, ∑ a ∈ I.adjacencies,
    (α * (1 - if a ∈ lab v then 1 else 0) * I.weight v a +
      (1 - α) * (I.parent v).elim 0 fun u => if (a ∈ lab u ↔ a ∈ lab v) then 0 else 1)

/-- **Optimal weighted SCJ labelings.** For an instance with finitely many nodes and a real number
$\alpha$, a labeling $\lambda$ is optimal when its weighted SCJ objective is the least among all
labelings: $D(\lambda) \le D(\mu)$ for every labeling $\mu$ of the instance.

Source: [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(Definition 2, p. 3)][luhmann2016scj], which is stated there for $\alpha \in [0, 1]$. -/
def IsOptimal [Fintype V] (α : ℝ) (lab : V → Finset (Sym2 (Fin N × Bool))) : Prop :=
  I.IsLabeling lab ∧ ∀ lab', I.IsLabeling lab' → I.objective α lab ≤ I.objective α lab'

/-- **Global adjacency graph of a weighted SCJ instance.** The simple graph on the $2N$
extremities of an instance in which two distinct extremities $x$ and $y$ are adjacent when
$\{x, y\} \in \mathrm{adj}(v)$ for some node $v$ that is not a leaf, that is when $\{x, y\}$ is
a candidate adjacency of some internal node.

Source: introduced here, for the global adjacency graph of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(Definition 4, p. 3)][luhmann2016scj], which is defined there on the extremities that occur in
some candidate adjacency, with an edge for each candidate adjacency joining extremities of
distinct markers, labelled with the internal nodes having it as a candidate; the graph on all
marker extremities is that of the ATLAS roadmap page
*Weighted SCJ small parsimony for ancestral gene adjacencies*. -/
def adjacencyGraph : SimpleGraph (Fin N × Bool) :=
  SimpleGraph.fromRel fun x y => ∃ v, ¬ I.IsLeaf v ∧ s(x, y) ∈ I.adj v

open Classical in
/-- **A weighted SCJ instance restricted to a component.** For a connected component $K$ of the
global adjacency graph of an instance, the instance with the same nodes, parents and weights in
which every node $v$ keeps only the adjacencies of $\mathrm{adj}(v)$ whose two extremities lie in
$K$.

Source: introduced here, for the subproblem of a connected component of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§3.1, p. 4)][luhmann2016scj], which is defined there with the edges of the component as its set
of adjacencies. -/
noncomputable def restrict (K : I.adjacencyGraph.ConnectedComponent) : Instance N V where
  parent := I.parent
  adj v := (I.adj v).filter (· ∈ K.supp.sym2)
  weight := I.weight

/-! ### Unfolding lemmas -/

-- Unfolds `IsLeaf`.
theorem isLeaf_iff {v : V} : I.IsLeaf v ↔ ∀ u, I.parent u ≠ some v := by
  rw [IsLeaf]

-- Unfolds `IsLabeling`.
theorem isLabeling_iff {lab : V → Finset (Sym2 (Fin N × Bool))} :
    I.IsLabeling lab ↔
      ∀ v, (I.IsLeaf v → lab v = I.adj v) ∧
        (¬ I.IsLeaf v → lab v ⊆ I.adj v ∧ IsConsistent (lab v)) := by
  rw [IsLabeling]

-- Unfolds `adjacencies`.
theorem adjacencies_def [Fintype V] : I.adjacencies = univ.biUnion I.adj := by
  rw [adjacencies]

-- Membership in `adjacencies`.
theorem mem_adjacencies [Fintype V] {a : Sym2 (Fin N × Bool)} :
    a ∈ I.adjacencies ↔ ∃ v, a ∈ I.adj v := by
  simp only [adjacencies_def, mem_biUnion, mem_univ, true_and]

-- Unfolds `objective`.
theorem objective_def [Fintype V] (α : ℝ) (lab : V → Finset (Sym2 (Fin N × Bool))) :
    I.objective α lab = ∑ v, ∑ a ∈ I.adjacencies,
      (α * (1 - if a ∈ lab v then 1 else 0) * I.weight v a +
        (1 - α) * (I.parent v).elim 0 fun u => if (a ∈ lab u ↔ a ∈ lab v) then 0 else 1) := by
  rw [objective]

-- Unfolds `IsOptimal`.
theorem isOptimal_iff [Fintype V] {α : ℝ} {lab : V → Finset (Sym2 (Fin N × Bool))} :
    I.IsOptimal α lab ↔
      I.IsLabeling lab ∧ ∀ lab', I.IsLabeling lab' → I.objective α lab ≤ I.objective α lab' := by
  rw [IsOptimal]

-- Unfolds the adjacency relation of `adjacencyGraph`.
theorem adjacencyGraph_adj {x y : Fin N × Bool} :
    I.adjacencyGraph.Adj x y ↔ x ≠ y ∧
      ((∃ v, ¬ I.IsLeaf v ∧ s(x, y) ∈ I.adj v) ∨ ∃ v, ¬ I.IsLeaf v ∧ s(y, x) ∈ I.adj v) := by
  rw [adjacencyGraph, SimpleGraph.fromRel_adj]

-- The parents of `restrict`.
theorem restrict_parent (K : I.adjacencyGraph.ConnectedComponent) :
    (I.restrict K).parent = I.parent := by
  simp only [restrict]

open Classical in
-- The adjacencies of `restrict`.
theorem restrict_adj (K : I.adjacencyGraph.ConnectedComponent) (v : V) :
    (I.restrict K).adj v = (I.adj v).filter (· ∈ K.supp.sym2) := by
  simp only [restrict]

-- The weights of `restrict`.
theorem restrict_weight (K : I.adjacencyGraph.ConnectedComponent) :
    (I.restrict K).weight = I.weight := by
  simp only [restrict]

/-! ### Proof of the decomposition -/

variable {I}

-- A candidate adjacency of a node that is not a leaf lies in some component.
private theorem exists_mem_supp_sym2 {v : V} (hv : ¬ I.IsLeaf v) {a : Sym2 (Fin N × Bool)}
    (ha : a ∈ I.adj v) : ∃ K : I.adjacencyGraph.ConnectedComponent, a ∈ K.supp.sym2 := by
  induction a using Sym2.ind with
  | _ x y =>
    have hx : x ∈ (I.adjacencyGraph.connectedComponentMk x).supp :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    refine ⟨I.adjacencyGraph.connectedComponentMk x, Set.mk_mem_sym2_iff.mpr ⟨hx, ?_⟩⟩
    by_cases hxy : x = y
    · exact hxy ▸ hx
    · exact SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp _ hx
        ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hxy, Or.inl ⟨v, hv, ha⟩⟩)

-- An adjacency lies in at most one component.
private theorem eq_of_mem_supp_sym2 {K K' : I.adjacencyGraph.ConnectedComponent}
    {a : Sym2 (Fin N × Bool)} (h : a ∈ K.supp.sym2) (h' : a ∈ K'.supp.sym2) : K = K' :=
  SimpleGraph.ConnectedComponent.eq_of_common_vertex
    (Set.mem_sym2_iff_subset.mp h a.out_fst_mem) (Set.mem_sym2_iff_subset.mp h' a.out_fst_mem)

open Classical in
private theorem IsLabeling.restrict {lab : V → Finset (Sym2 (Fin N × Bool))} (h : I.IsLabeling lab)
    (K : I.adjacencyGraph.ConnectedComponent) :
    (I.restrict K).IsLabeling fun v => (lab v).filter (· ∈ K.supp.sym2) := by
  intro v
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · exact congrArg (Finset.filter (· ∈ K.supp.sym2)) ((h v).1 hv)
  · obtain ⟨hsub, hcons⟩ := (h v).2 hv
    exact ⟨filter_subset_filter _ hsub, IsConsistent.subset hcons (filter_subset _ _)⟩

open Classical in
-- The labeling glued from labelings of the restricted instances.
private noncomputable def glue (I : Instance N V)
    (μ : I.adjacencyGraph.ConnectedComponent → V → Finset (Sym2 (Fin N × Bool))) :
    V → Finset (Sym2 (Fin N × Bool)) :=
  fun v => if I.IsLeaf v then I.adj v else (I.adj v).filter fun a => ∃ K, a ∈ μ K v

private theorem mem_glue_of_not_isLeaf
    {μ : I.adjacencyGraph.ConnectedComponent → V → Finset (Sym2 (Fin N × Bool))} {v : V}
    (hv : ¬ I.IsLeaf v) {a : Sym2 (Fin N × Bool)} :
    a ∈ glue I μ v ↔ a ∈ I.adj v ∧ ∃ K, a ∈ μ K v := by
  classical
  simp only [glue, ite_eq_right hv, mem_filter]

private theorem mem_supp_sym2_of_mem
    {μ : I.adjacencyGraph.ConnectedComponent → V → Finset (Sym2 (Fin N × Bool))}
    (hμ : ∀ K, (I.restrict K).IsLabeling (μ K)) {K : I.adjacencyGraph.ConnectedComponent}
    {v : V} {a : Sym2 (Fin N × Bool)} (ha : a ∈ μ K v) : a ∈ K.supp.sym2 := by
  classical
  by_cases hv : I.IsLeaf v
  · have h := ((hμ K v).1 hv).subst (motive := fun s => a ∈ s) ha
    exact (mem_filter.mp h).2
  · exact (mem_filter.mp (((hμ K v).2 hv).1 ha)).2

private theorem isLabeling_glue
    {μ : I.adjacencyGraph.ConnectedComponent → V → Finset (Sym2 (Fin N × Bool))}
    (hμ : ∀ K, (I.restrict K).IsLabeling (μ K)) : I.IsLabeling (glue I μ) := by
  classical
  intro v
  refine ⟨fun hv => by simp only [glue, ite_eq_left hv], fun hv => ⟨fun a ha => ?_, ?_⟩⟩
  · exact ((mem_glue_of_not_isLeaf hv).mp ha).1
  · intro x y z hy hz
    obtain ⟨-, K, hyK⟩ := (mem_glue_of_not_isLeaf hv).mp hy
    obtain ⟨-, K', hzK'⟩ := (mem_glue_of_not_isLeaf hv).mp hz
    have hK : K = K' := SimpleGraph.ConnectedComponent.eq_of_common_vertex
      (Set.mk_mem_sym2_iff.mp (mem_supp_sym2_of_mem hμ hyK)).1
      (Set.mk_mem_sym2_iff.mp (mem_supp_sym2_of_mem hμ hzK')).1
    subst hK
    exact (((hμ K v).2 hv).2) x y z hyK hzK'

open Classical in
private theorem restrict_glue
    {μ : I.adjacencyGraph.ConnectedComponent → V → Finset (Sym2 (Fin N × Bool))}
    (hμ : ∀ K, (I.restrict K).IsLabeling (μ K)) (K : I.adjacencyGraph.ConnectedComponent) :
    (fun v => (glue I μ v).filter (· ∈ K.supp.sym2)) = μ K := by
  funext v
  by_cases hv : I.IsLeaf v
  · simp only [glue, ite_eq_left hv]
    exact ((hμ K v).1 hv).symm
  · ext a
    rw [mem_filter, mem_glue_of_not_isLeaf hv]
    constructor
    · rintro ⟨⟨-, K', ha⟩, hK⟩
      rwa [eq_of_mem_supp_sym2 (mem_supp_sym2_of_mem hμ ha) hK] at ha
    · intro ha
      have h := mem_filter.mp (((hμ K v).2 hv).1 ha)
      exact ⟨⟨h.1, K, ha⟩, h.2⟩

open Classical in
private theorem glue_restrict {lab : V → Finset (Sym2 (Fin N × Bool))} (h : I.IsLabeling lab) :
    glue I (fun K v => (lab v).filter (· ∈ K.supp.sym2)) = lab := by
  funext v
  by_cases hv : I.IsLeaf v
  · simp only [glue, ite_eq_left hv]
    exact ((h v).1 hv).symm
  · ext a
    rw [mem_glue_of_not_isLeaf hv]
    constructor
    · rintro ⟨-, K, ha⟩
      exact (mem_filter.mp ha).1
    · intro ha
      have ha' := ((h v).2 hv).1 ha
      obtain ⟨K, hK⟩ := exists_mem_supp_sym2 hv ha'
      exact ⟨ha', K, mem_filter.mpr ⟨ha, hK⟩⟩

-- The summand of the objective at the node `v` and the adjacency `a`.
private noncomputable def summand (I : Instance N V) (α : ℝ)
    (lab : V → Finset (Sym2 (Fin N × Bool))) (v : V) (a : Sym2 (Fin N × Bool)) : ℝ :=
  α * (1 - if a ∈ lab v then 1 else 0) * I.weight v a +
    (1 - α) * (I.parent v).elim 0 fun u => if (a ∈ lab u ↔ a ∈ lab v) then 0 else 1

private theorem objective_eq_sum_summand [Fintype V] (α : ℝ)
    (lab : V → Finset (Sym2 (Fin N × Bool))) :
    I.objective α lab = ∑ v, ∑ a ∈ I.adjacencies, summand I α lab v a :=
  rfl

-- The summand depends on a labeling only through the memberships of its adjacency.
private theorem summand_congr (α : ℝ) {lab lab' : V → Finset (Sym2 (Fin N × Bool))}
    {a : Sym2 (Fin N × Bool)} (h : ∀ w, a ∈ lab w ↔ a ∈ lab' w) (v : V) :
    summand I α lab v a = summand I α lab' v a := by
  unfold summand
  simp only [h]

open Classical in
private theorem summand_restrict (α : ℝ) (K : I.adjacencyGraph.ConnectedComponent)
    (lab : V → Finset (Sym2 (Fin N × Bool))) {a : Sym2 (Fin N × Bool)} (ha : a ∈ K.supp.sym2)
    (v : V) :
    summand (I.restrict K) α (fun w => (lab w).filter (· ∈ K.supp.sym2)) v a =
      summand I α lab v a := by
  have h : ∀ w, a ∈ (lab w).filter (· ∈ K.supp.sym2) ↔ a ∈ lab w := fun w => by
    simp only [mem_filter, ha, and_true]
  unfold summand
  simp only [restrict, h]

open Classical in
-- The objective is the objective of the restriction to `K` plus a sum over the adjacencies that
-- do not lie in `K`.
private theorem objective_eq_restrict_add [Fintype V] (α : ℝ)
    (K : I.adjacencyGraph.ConnectedComponent) (lab : V → Finset (Sym2 (Fin N × Bool))) :
    I.objective α lab = (I.restrict K).objective α (fun w => (lab w).filter (· ∈ K.supp.sym2)) +
      ∑ v, ∑ a ∈ I.adjacencies.filter (fun a => a ∉ K.supp.sym2), summand I α lab v a := by
  have hA : (I.restrict K).adjacencies = I.adjacencies.filter (· ∈ K.supp.sym2) :=
    (filter_biUnion _ _ _).symm
  rw [objective_eq_sum_summand, objective_eq_sum_summand, hA, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter_add_sum_filter_not I.adjacencies (· ∈ K.supp.sym2)]
  congr 1
  exact sum_congr rfl fun a ha => (summand_restrict α K lab (mem_filter.mp ha).2 v).symm

-- Two glued labelings whose families agree away from `K` agree on every adjacency that does not
-- lie in `K`.
private theorem mem_glue_iff_of_agree
    {μ μ' : I.adjacencyGraph.ConnectedComponent → V → Finset (Sym2 (Fin N × Bool))}
    (hμ : ∀ K, (I.restrict K).IsLabeling (μ K)) (hμ' : ∀ K, (I.restrict K).IsLabeling (μ' K))
    {K : I.adjacencyGraph.ConnectedComponent} (hagree : ∀ K', K' ≠ K → μ K' = μ' K')
    {a : Sym2 (Fin N × Bool)} (ha : a ∉ K.supp.sym2) (w : V) :
    a ∈ glue I μ w ↔ a ∈ glue I μ' w := by
  classical
  by_cases hw : I.IsLeaf w
  · simp only [glue, ite_eq_left hw]
  · rw [mem_glue_of_not_isLeaf hw, mem_glue_of_not_isLeaf hw]
    refine and_congr_right fun _ => ⟨fun ⟨K', h⟩ => ⟨K', ?_⟩, fun ⟨K', h⟩ => ⟨K', ?_⟩⟩
    · have hK' : K' ≠ K := fun hK => ha (hK ▸ mem_supp_sym2_of_mem hμ h)
      rwa [← hagree K' hK']
    · have hK' : K' ≠ K := fun hK => ha (hK ▸ mem_supp_sym2_of_mem hμ' h)
      rwa [hagree K' hK']

-- Changing a family of labelings of the restricted instances at one component `K` changes the
-- objective of the glued labeling by the change of the objective of the restriction to `K`.
private theorem objective_glue_sub [Fintype V] (α : ℝ)
    {μ μ' : I.adjacencyGraph.ConnectedComponent → V → Finset (Sym2 (Fin N × Bool))}
    (hμ : ∀ K, (I.restrict K).IsLabeling (μ K)) (hμ' : ∀ K, (I.restrict K).IsLabeling (μ' K))
    {K : I.adjacencyGraph.ConnectedComponent} (hagree : ∀ K', K' ≠ K → μ K' = μ' K') :
    I.objective α (glue I μ) - (I.restrict K).objective α (μ K) =
      I.objective α (glue I μ') - (I.restrict K).objective α (μ' K) := by
  classical
  rw [objective_eq_restrict_add α K (glue I μ), objective_eq_restrict_add α K (glue I μ'),
    restrict_glue hμ K, restrict_glue hμ' K, add_sub_cancel_left, add_sub_cancel_left]
  refine sum_congr rfl fun v _ => sum_congr rfl fun a ha => summand_congr α
    (fun w => mem_glue_iff_of_agree hμ hμ' hagree (mem_filter.mp ha).2 w) v

/-! ### The decomposition and the case `α = 0` -/

variable (I)

open Classical in
/-- **Optimal weighted SCJ labelings decompose over components.** Let an instance give finitely
many nodes $v$ an optional parent, a finite set $\mathrm{adj}(v)$ of adjacencies (unordered pairs
of extremities, marker $i$ of $N$ markers having the extremities $(i, \mathrm{false})$ and
$(i, \mathrm{true})$) and real weights $w_{v,a}$, the leaves being the nodes that are no node's
parent. A labeling $\lambda$ has $\lambda(v) = \mathrm{adj}(v)$ at every leaf $v$ and a consistent
$\lambda(v) \subseteq \mathrm{adj}(v)$, no extremity lying in two of its adjacencies, at every
other node $v$. For a real number $\alpha$, a labeling is optimal when it minimizes, over all
labelings, the objective

$$D(\lambda) = \sum_{v} \sum_{a \in A}
  \bigl(\alpha (1 - p_{v,a}) w_{v,a} + (1 - \alpha) c_{v,a}\bigr),$$

where $A = \bigcup_v \mathrm{adj}(v)$, $p_{v,a}$ is $1$ if $a \in \lambda(v)$ and $0$ otherwise,
and $c_{v,a}$ is $1$ if $v$ has a parent $u$ and exactly one of $\lambda(u)$ and $\lambda(v)$
contains $a$, and $0$ otherwise. In the global adjacency graph on the $2N$ extremities, two
distinct extremities $x$ and $y$ are adjacent when $\{x, y\} \in \mathrm{adj}(v)$ for some node
$v$ that is not a leaf, and the instance restricted to a connected component $K$ of this graph
keeps, at every node $v$, only the adjacencies of $\mathrm{adj}(v)$ whose two extremities lie in
$K$.

Then restricting a labeling $\lambda$ to each component $K$, that is keeping at every node $v$
only the adjacencies of $\lambda(v)$ whose two extremities lie in $K$, is a bijection from the
optimal labelings of the instance onto the families, indexed by the components $K$, of optimal
labelings of the instances restricted to $K$. Up to this bijection, the optimal labelings of the
instance are the product, over the components, of the optimal labelings of the restricted
instances.

Source: [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(Lemma 1, p. 4)][luhmann2016scj], which is stated there for $\alpha \in [0, 1]$ and the
source's instances (a rooted tree, weights in $[0, 1]$), with the global adjacency graph on the
extremities that occur in candidate adjacencies, its edges joining extremities of distinct markers
(Definition 4, p. 3), and with the edges of a component as the adjacencies of its subproblem
(§3.1, p. 4); the graph on all marker extremities is that of
the ATLAS roadmap page *Weighted SCJ small parsimony for ancestral gene adjacencies*;
derived here for every instance with finitely many nodes and every real $\alpha$. -/
theorem exists_optimal_equiv_pi [Fintype V] (α : ℝ) :
    ∃ e : {lab // I.IsOptimal α lab} ≃
        ((K : I.adjacencyGraph.ConnectedComponent) → {lab // (I.restrict K).IsOptimal α lab}),
      ∀ lab K, (e lab K).1 = fun v => (lab.1 v).filter (· ∈ K.supp.sym2) := by
  have fwd : ∀ lab, I.IsOptimal α lab → ∀ K, (I.restrict K).IsOptimal α
      (fun v => (lab v).filter (· ∈ K.supp.sym2)) := by
    intro lab hlab K
    refine ⟨hlab.1.restrict K, fun μ hμ => ?_⟩
    let ν : I.adjacencyGraph.ConnectedComponent → V → Finset (Sym2 (Fin N × Bool)) :=
      fun K' v => (lab v).filter (· ∈ K'.supp.sym2)
    have hνl : ∀ K', (I.restrict K').IsLabeling (ν K') := fun K' => hlab.1.restrict K'
    let ν' := Function.update ν K μ
    have hν'l : ∀ K', (I.restrict K').IsLabeling (ν' K') := by
      intro K'
      by_cases hK : K' = K
      · subst hK
        simpa [ν'] using hμ
      · simpa [ν', Function.update_of_ne hK] using hνl K'
    have hagree : ∀ K', K' ≠ K → ν K' = ν' K' := fun K' hK => by
      simp [ν', Function.update_of_ne hK]
    have h := objective_glue_sub α hνl hν'l hagree
    rw [glue_restrict hlab.1] at h
    have hle := hlab.2 _ (isLabeling_glue hν'l)
    have hK : ν' K = μ := by simp [ν']
    rw [hK] at h
    linarith
  have bwd : ∀ μ : I.adjacencyGraph.ConnectedComponent → V → Finset (Sym2 (Fin N × Bool)),
      (∀ K, (I.restrict K).IsOptimal α (μ K)) → I.IsOptimal α (glue I μ) := by
    intro μ hμ
    have hμl : ∀ K, (I.restrict K).IsLabeling (μ K) := fun K => (hμ K).1
    refine ⟨isLabeling_glue hμl, fun lab' hlab' => ?_⟩
    have : Fintype I.adjacencyGraph.ConnectedComponent := Fintype.ofFinite _
    let mix : Finset I.adjacencyGraph.ConnectedComponent →
        I.adjacencyGraph.ConnectedComponent → V → Finset (Sym2 (Fin N × Bool)) :=
      fun S K => if K ∈ S then μ K else fun v => (lab' v).filter (· ∈ K.supp.sym2)
    have hmixl : ∀ S K, (I.restrict K).IsLabeling (mix S K) := by
      intro S K
      by_cases hK : K ∈ S
      · simpa [mix, hK] using hμl K
      · simpa [mix, hK] using hlab'.restrict K
    have key : ∀ S, I.objective α (glue I (mix S)) ≤ I.objective α lab' := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h0 : mix ∅ = fun K v => (lab' v).filter (· ∈ K.supp.sym2) := by
          funext K
          simp [mix]
        rw [h0, glue_restrict hlab']
      | insert K S hKS ih =>
        have hagree : ∀ K', K' ≠ K → mix (insert K S) K' = mix S K' := by
          intro K' hK'
          simp [mix, hK']
        have h := objective_glue_sub α (hmixl (insert K S)) (hmixl S) hagree
        have h1 : mix (insert K S) K = μ K := by simp [mix]
        have h2 : mix S K = fun v => (lab' v).filter (· ∈ K.supp.sym2) := by simp [mix, hKS]
        rw [h1, h2] at h
        have hle := (hμ K).2 _ (hlab'.restrict K)
        linarith
    have huniv : mix univ = μ := by
      funext K
      simp [mix]
    simpa [huniv] using key univ
  exact ⟨{ toFun := fun lab K => ⟨fun v => (lab.1 v).filter (· ∈ K.supp.sym2), fwd lab.1 lab.2 K⟩
           invFun := fun μ => ⟨glue I fun K => (μ K).1, bwd _ fun K => (μ K).2⟩
           left_inv := fun lab => Subtype.ext (glue_restrict lab.2.1)
           right_inv := fun μ => funext fun K =>
             Subtype.ext (restrict_glue (fun K => (μ K).2.1) K) }, fun _ _ => rfl⟩

/-- **For $\alpha = 0$ the weighted SCJ objective is the total SCJ distance.** Let an instance
give finitely many nodes $v$ an optional parent, a finite set $\mathrm{adj}(v)$ of adjacencies
(unordered pairs of extremities of $N$ markers) and real weights $w_{v,a}$, and let $\lambda$ map
every node $v$ to a subset $\lambda(v)$ of $A = \bigcup_w \mathrm{adj}(w)$. For a real number
$\alpha$ the objective is

$$D(\lambda) = \sum_{v} \sum_{a \in A}
  \bigl(\alpha (1 - p_{v,a}) w_{v,a} + (1 - \alpha) c_{v,a}\bigr),$$

where $p_{v,a}$ is $1$ if $a \in \lambda(v)$ and $0$ otherwise, and $c_{v,a}$ is $1$ if $v$ has a
parent $u$ and exactly one of $\lambda(u)$ and $\lambda(v)$ contains $a$, and $0$ otherwise. At
$\alpha = 0$ it is the sum, over the nodes $v$ with a parent $u$, of the SCJ distance
$|\lambda(u) \setminus \lambda(v)| + |\lambda(v) \setminus \lambda(u)|$, the number of
adjacencies gained or lost on the branch from $u$ to $v$.

Source: [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§2.2, Definition 1 and the SCJ distance, p. 2; §2.4, p. 3)][luhmann2016scj], which reduces the
case $\alpha = 0$ to the small parsimony problem for the SCJ distance; the identity is derived
here for every instance with finitely many nodes. -/
theorem objective_zero [Fintype V] (lab : V → Finset (Sym2 (Fin N × Bool)))
    (h : ∀ v, lab v ⊆ I.adjacencies) :
    I.objective 0 lab =
      ((∑ v, (I.parent v).elim 0 fun u => (lab u \ lab v).card + (lab v \ lab u).card : ℕ) :
        ℝ) := by
  rw [Nat.cast_sum]
  unfold objective
  refine sum_congr rfl fun v _ => ?_
  rcases I.parent v with _ | u
  · simp
  · have hfilter : I.adjacencies.filter (fun a => ¬ (a ∈ lab u ↔ a ∈ lab v)) =
        (lab u \ lab v) ∪ (lab v \ lab u) := by
      ext a
      simp only [mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨-, ha⟩
        tauto
      · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
        · exact ⟨h u hu, by tauto⟩
        · exact ⟨h v hv, by tauto⟩
    simp only [zero_mul, zero_add, sub_zero, one_mul, Option.elim_some]
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one, hfilter,
      card_union_of_disjoint disjoint_sdiff_sdiff, Nat.cast_add]

end Instance

/-! ### Instances on finite data -/

section Encoded

open MetaMathlibExt

/-- **Weighted SCJ instances as finite data.** A pair $(N, L)$ of a number $N$ of markers and a
list $L$ of nodes $0, \dots, |L| - 1$: node $k$ is a pair $(q_k, E_k)$ of a natural number $q_k$,
the index of its parent, and a list $E_k$ of entries $((x, y), (a, b))$, each a pair of
extremities $x = (i, s)$ and $y = (j, t)$, given by marker indices $i, j$ and sides
$s, t \in \{\mathrm{false}, \mathrm{true}\}$, with natural numbers $a$ and $b$ giving the weight
$a / b$ (which is $0$ when $b = 0$).

Source: introduced here, for the instances of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(Definition 2, p. 3)][luhmann2016scj], which are stated there with real weights. -/
abbrev RawInstance := ℕ × List (ℕ × List (((ℕ × Bool) × (ℕ × Bool)) × ℕ × ℕ))

namespace RawInstance

variable (r : RawInstance)

/-- **Adjacencies of weighted SCJ finite data.** For finite data with $N$ markers, the pair of
extremities $((i, s), (j, t))$ names the adjacency $\{(i, s), (j, t)\}$ when $i < N$, $j < N$
and $i \ne j$, and names no adjacency otherwise.

Source: introduced here, for the adjacencies of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§2.1, p. 2; Definition 4, p. 3)][luhmann2016scj], which join extremities of distinct markers
there. -/
def toAdjacency (e : (ℕ × Bool) × (ℕ × Bool)) : Option (Sym2 (Fin r.1 × Bool)) :=
  if h : e.1.1 < r.1 ∧ e.2.1 < r.1 ∧ e.1.1 ≠ e.2.1 then
    some s((⟨e.1.1, h.1⟩, e.1.2), (⟨e.2.1, h.2.1⟩, e.2.2))
  else none

/-- **The weighted SCJ instance of finite data.** For finite data $(N, L)$, the instance on the
markers $0, \dots, N - 1$ and the nodes $0, \dots, |L| - 1$ in which node $k$, where
$L_k = (q_k, E_k)$, has the parent $q_k$ if $0 < k$ and $q_k < k$, and no parent otherwise; the
set $\mathrm{adj}(k)$ consists of the adjacencies named by the pairs of extremities of the
entries of $E_k$; and the weight of an adjacency $a$ at $k$ is $a' / b'$ for the first entry
$((x, y), (a', b'))$ of $E_k$ whose pair names $a$, and $0$ if there is none.

Source: introduced here, for the instances of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(Definition 2, p. 3)][luhmann2016scj]. -/
noncomputable def toInstance : Instance r.1 (Fin r.2.length) where
  parent v := if h : 0 < v.1 ∧ r.2[v].1 < v.1 then some ⟨r.2[v].1, h.2.trans v.2⟩ else none
  adj v := (r.2[v].2.filterMap fun e => r.toAdjacency e.1).toFinset
  weight v a := match r.2[v].2.find? (fun e => r.toAdjacency e.1 = some a) with
    | some e => (e.2.1 : ℝ) / e.2.2
    | none => 0

/-- **Well-formed weighted SCJ finite data.** Finite data $(N, L)$ are well formed when $L$ has at
least one node, every node $k > 0$ has a parent index $q_k < k$ (a rooted tree with root $0$),
every entry $((x, y), (a, b))$ has $a \le b$ (weights in $[0, 1]$), and the genome
$\mathrm{adj}(v)$ of every leaf $v$ of the instance of the data is consistent.

Source: introduced here, for the instances of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§2.3 and Definition 2, pp. 2–3)][luhmann2016scj], whose trees are rooted, whose leaves carry
consistent genomes and whose weights lie in $[0, 1]$ there. -/
def WellFormed : Prop :=
  r.2 ≠ [] ∧ (∀ v : Fin r.2.length, 0 < v.1 → r.2[v].1 < v.1) ∧
    (∀ v : Fin r.2.length, ∀ e ∈ r.2[v].2, e.2.1 ≤ e.2.2) ∧
    ∀ v, r.toInstance.IsLeaf v → IsConsistent (r.toInstance.adj v)

-- Unfolds `toAdjacency`.
theorem toAdjacency_def (e : (ℕ × Bool) × (ℕ × Bool)) :
    r.toAdjacency e = if h : e.1.1 < r.1 ∧ e.2.1 < r.1 ∧ e.1.1 ≠ e.2.1 then
      some s((⟨e.1.1, h.1⟩, e.1.2), (⟨e.2.1, h.2.1⟩, e.2.2)) else none := by
  rw [toAdjacency]

-- The parents of `toInstance`.
theorem toInstance_parent (v : Fin r.2.length) :
    r.toInstance.parent v =
      if h : 0 < v.1 ∧ r.2[v].1 < v.1 then some ⟨r.2[v].1, h.2.trans v.2⟩ else none := by
  simp only [toInstance]

-- The adjacencies of `toInstance`.
theorem toInstance_adj (v : Fin r.2.length) :
    r.toInstance.adj v = (r.2[v].2.filterMap fun e => r.toAdjacency e.1).toFinset := by
  simp only [toInstance]

-- The weights of `toInstance`.
theorem toInstance_weight (v : Fin r.2.length) (a : Sym2 (Fin r.1 × Bool)) :
    r.toInstance.weight v a =
      (r.2[v].2.find? fun e => r.toAdjacency e.1 = some a).elim 0
        fun e => (e.2.1 : ℝ) / e.2.2 := by
  unfold toInstance
  dsimp only
  split
  next e h => simp only [h, Option.elim]
  next h => simp only [h, Option.elim]

-- Unfolds `WellFormed`.
theorem wellFormed_iff :
    r.WellFormed ↔ r.2 ≠ [] ∧ (∀ v : Fin r.2.length, 0 < v.1 → r.2[v].1 < v.1) ∧
      (∀ v : Fin r.2.length, ∀ e ∈ r.2[v].2, e.2.1 ≤ e.2.2) ∧
      ∀ v, r.toInstance.IsLeaf v → IsConsistent (r.toInstance.adj v) := by
  rw [WellFormed]

end RawInstance

open Classical in
/-- **Weighted SCJ labeling as a decision problem.** For a real number $\alpha$, the decision
problem accepts a bitstring exactly when it decodes, under the canonical bitstring encoding, to
finite data $(N, L)$ and a budget $((a_1, b_1), (a_2, b_2))$ of natural numbers such that the data
are well formed and some labeling $\lambda$ of their instance has
$D(\lambda) \le (1 - \alpha) a_1 / b_1 + \alpha a_2 / b_2$, with $a / 0 = 0$; it rejects every
other bitstring. A budget with $a_1 / b_1 = a_2 / b_2 = q$ is the budget $q$.

Here the data have $N$ markers and the nodes $0, \dots, |L| - 1$, node $k$ being a pair
$(q_k, E_k)$ of a parent index and a list of entries $((x, y), (a, b))$ of two extremities and
two natural numbers; they are well formed when there is a node, every node $k > 0$ has
$q_k < k$ (a tree rooted at $0$), every entry has $a \le b$, and every leaf has a consistent
genome. In their instance the parent of a node $k > 0$ is $q_k$; $\mathrm{adj}(k)$
is the set of the adjacencies $\{x, y\}$ of the entries of $E_k$ that join extremities of two
distinct markers below $N$, which is the genome of $k$ if $k$ is a leaf (no node has the parent
$k$) and the set of candidate adjacencies of $k$ otherwise; and the weight $w_{k,e}$ of an
adjacency $e$ is $a / b$ for the first entry of $E_k$ naming $e$, and $0$ if there is none. A
labeling $\lambda$ keeps the genome at every leaf and takes a consistent set
$\lambda(k) \subseteq \mathrm{adj}(k)$, no extremity lying in two of its adjacencies, at every
other node, and

$$D(\lambda) = \sum_{k} \sum_{e \in A}
  \bigl(\alpha (1 - p_{k,e}) w_{k,e} + (1 - \alpha) c_{k,e}\bigr),$$

where $A = \bigcup_k \mathrm{adj}(k)$, $p_{k,e}$ is $1$ if $e \in \lambda(k)$ and $0$ otherwise,
and $c_{k,e}$ is $1$ if $k$ has a parent $u$ and exactly one of $\lambda(u)$ and $\lambda(k)$
contains $e$, and $0$ otherwise.

Source: introduced here, for the weighted SCJ labeling problem of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(Definition 2, p. 3)][luhmann2016scj], whose NP-hardness proof compares the cost of a labeling
with the bound $(1 - \alpha)(6n - 2k) + 2 \alpha n$ for natural numbers $n$ and $k$ (appendix,
p. 14). -/
noncomputable def weightedSCJDec (α : ℝ) : ComplexityTheory.DecisionProblem := fun s =>
  match BitstringEncoding.bitDecode (α := RawInstance × (ℕ × ℕ) × (ℕ × ℕ)) s with
  | some (r, (a₁, b₁), (a₂, b₂)) => decide (r.WellFormed ∧ ∃ lab, r.toInstance.IsLabeling lab ∧
      r.toInstance.objective α lab ≤ (1 - α) * ((a₁ : ℝ) / b₁) + α * ((a₂ : ℝ) / b₂))
  | none => false

open Classical in
-- `weightedSCJDec` on a bitstring that decodes to data and a budget.
theorem weightedSCJDec_eq_true_iff_of_bitDecode {α : ℝ} {s : List Bool} {r : RawInstance}
    {a₁ b₁ a₂ b₂ : ℕ} (h : BitstringEncoding.bitDecode s = some (r, (a₁, b₁), (a₂, b₂))) :
    weightedSCJDec α s = true ↔ r.WellFormed ∧ ∃ lab, r.toInstance.IsLabeling lab ∧
      r.toInstance.objective α lab ≤ (1 - α) * ((a₁ : ℝ) / b₁) + α * ((a₂ : ℝ) / b₂) := by
  unfold weightedSCJDec
  rw [h]
  exact decide_eq_true_iff

-- `weightedSCJDec` on a bitstring that decodes to no data and budget.
theorem weightedSCJDec_eq_false_of_bitDecode {α : ℝ} {s : List Bool}
    (h : BitstringEncoding.bitDecode (α := RawInstance × (ℕ × ℕ) × (ℕ × ℕ)) s = none) :
    weightedSCJDec α s = false := by
  unfold weightedSCJDec
  rw [h]

open Classical in
/-- **The weighted SCJ decision problem on encoded instances.** For a real number $\alpha$,
finite data $r = (N, L)$ and a budget $((a_1, b_1), (a_2, b_2))$ of natural numbers, the
weighted SCJ decision problem for $\alpha$ accepts the canonical bitstring encoding of the triple
exactly when $r$ is well formed and some labeling $\lambda$ of the instance that $r$ describes has
weighted SCJ objective $D(\lambda) \le (1 - \alpha) a_1 / b_1 + \alpha a_2 / b_2$, with
$a / 0 = 0$.

Here node $k$ of $L$ is a pair $(q_k, E_k)$ of a parent index and a list of entries
$((x, y), (a, b))$ of two extremities and two natural numbers. The instance that $r$ describes has
the nodes $0, \dots, |L| - 1$; node $k$ has the parent $q_k$ if $0 < k$ and $q_k < k$, and no
parent otherwise; $\mathrm{adj}(k)$ is the set of the adjacencies $\{x, y\}$ of the entries of
$E_k$ that join extremities of two distinct markers below $N$; and the weight $w_{k,e}$ of an
adjacency $e$ at $k$ is $a / b$ for the first entry of $E_k$ naming $e$, and $0$ if there is none.
A labeling $\lambda$ has $\lambda(k) = \mathrm{adj}(k)$ at every leaf $k$ (no node has the parent
$k$) and a consistent $\lambda(k) \subseteq \mathrm{adj}(k)$, no extremity lying in two of its
adjacencies, at every other node, and

$$D(\lambda) = \sum_{k} \sum_{e \in A}
  \bigl(\alpha (1 - p_{k,e}) w_{k,e} + (1 - \alpha) c_{k,e}\bigr),$$

where $A = \bigcup_k \mathrm{adj}(k)$, $p_{k,e}$ is $1$ if $e \in \lambda(k)$ and $0$ otherwise,
and $c_{k,e}$ is $1$ if $k$ has a parent $u$ and exactly one of $\lambda(u)$ and $\lambda(k)$
contains $e$, and $0$ otherwise. The data are well formed when there is a node, every node $k > 0$
has $q_k < k$, every entry has $a \le b$, and every leaf has a consistent genome.

Source: derived here. -/
theorem weightedSCJDec_bitEncode (α : ℝ) (r : RawInstance) (a₁ b₁ a₂ b₂ : ℕ) :
    weightedSCJDec α (BitstringEncoding.bitEncode (r, (a₁, b₁), (a₂, b₂))) = true ↔
      r.WellFormed ∧ ∃ lab, r.toInstance.IsLabeling lab ∧
        r.toInstance.objective α lab ≤ (1 - α) * ((a₁ : ℝ) / b₁) + α * ((a₂ : ℝ) / b₂) := by
  unfold weightedSCJDec
  rw [BitstringEncoding.bitDecode_bitEncode]
  exact decide_eq_true_iff

end Encoded

end Domains.Biology.Phylogenetics.WeightedSCJParsimony
