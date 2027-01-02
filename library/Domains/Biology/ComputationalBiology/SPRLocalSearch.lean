/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Subtree prune and regraft neighborhoods and the duplication--loss cost

Bansal, Burleigh and Eulenstein define, for a rooted binary species tree `S`, the neighborhood
`SPR_S(v)` of the trees obtained by pruning the subtree below a non-root node `v` and regrafting it
on another edge of the planted tree (Definitions 6 and 7), and the duplication--loss cost
`Δ(G, S) = |Dup(G, S)| + Loss(G, S)` of a gene tree `G` with respect to `S` through the LCA mapping
(Definitions 1--5). This file states these notions on the rooted binary trees
`RootedBinTree` of `Domains.Biology.ComputationalBiology.LCAReconciliationCostsLtOfLe`, and the
local search problems SPR-Scoring and SPR-Restricted Scoring (Problems 2 and 3).

* `sprParent T v y` is the parent map that Definition 7's construction of `SPR_T(v, y)` produces,
  by pruning `T_v` and regrafting it above `y` (`y` outside `T_v`): the parent `u` of `v` is removed
  from its place, the sibling of `v` takes the parent of `u`, and `u` is reinserted on the
  edge above `y`.
  Regrafting above the root of `T` is the case `T.parent y = none`, where `u` becomes the root, as
  in the planted tree `Φ(T)` of Definition 6 (the root edge is contracted again). Regrafting above
  `u` or above the sibling of `v` leaves the tree unchanged, as in Definition 7. That it is then
  the parent map of a rooted binary tree is not proved here.
* `SPRNeighborhood T v` is the set of rooted binary trees whose parent map is `sprParent T v y` for
  some `y` outside `T_v`, and `SPRTrees T` is the union over the non-root nodes `v`. They are
  `SPR_T(v)` and `SPR_T` once every such map is shown to be a tree, which is not proved here.
* `labelSet`, `IsInduced` and `inducedDist` give the leaf set `Le(G)` of a gene tree and the
  distances `d_{S'}` of the leaf-induced species tree `S' = S[Le(G)]`.
* `dupSet`, `nodeLoss`, `totalLoss` and `dlCost` are `Dup(G, S)`, `Loss(G, S, g)`, `Loss(G, S)`
  and `Δ(G, S)` for the mapping `M` of a reconciliation; `lcaMap` is the LCA mapping `M_{G,S}` of
  Definition 1.
* `GeneTree`, `collectionCost`, `IsSPRScoringSolution` and `IsSPRRestrictedScoringSolution` are the
  collection `𝒢`, the cost `Δ(𝒢, S)` and the solutions of Problems 2 and 3.

Not stated: the running times of Lemma 9 and Theorems 1 and 2 (`O(km)`, `O(kmn)`, `O(kmn²)`),
which need a cost model for algorithms, and the TBR operation, which the paper describes only as an
SPR operation whose pruned subtree may be rerooted.

Source: M. S. Bansal, J. G. Burleigh and O. Eulenstein, "Efficient genome-scale phylogenetic
analysis under the duplication-loss and deep coalescence cost models", BMC Bioinformatics 11
(Suppl. 1) (2010) S42, doi:10.1186/1471-2105-11-s1-s42, Definitions 1--7 and Problems 2 and 3,
read in the published open-access text (PMC3009515).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SPRLocalSearch

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

/-! ### The SPR operation -/

section SPR

variable {V : Type*} [Fintype V]

open Classical in
/-- The parent map that Definition 7's construction of `SPR_T(v, y)` produces for `y` outside `T_v`
(that it is then the parent map of a rooted binary tree is not proved here). Let `u` be the parent
of `v`. For `y` outside `T_v`, the pruned subtree `T_v` stays attached to `u`. A proper descendant
`y` of `v` is excluded from `SPRNeighborhood`: for it this raw map need not keep `T_v`. If `y` is
`v`, its parent or its sibling, the tree is unchanged; otherwise `u` leaves its place (its other
child, the sibling of `v`, takes the parent of `u`), and is reinserted on the edge above `y`: `u`
takes the parent of `y` (none if `y` is the root) and becomes the parent of `y`. When `v` is the
root, there is nothing to prune and the map is `T.parent`. -/
noncomputable def sprParent (T : RootedBinTree V) (v y : V) : V → Option V :=
  match T.parent v with
  | none => T.parent
  | some u =>
    if y = u ∨ T.parent y = some u then T.parent
    else fun w =>
      if w = v then some u
      else if w = u then T.parent y
      else if w = y then some u
      else if T.parent w = some u then T.parent u
      else T.parent w

/-- `SPRNeighborhood T v` is the set of rooted binary trees `T'` whose parent map is
`sprParent T v y` for some `y` outside the subtree `T_v` of the non-root node `v`. It is `SPR_T(v)`
of Definition 7 once every such map is shown to be a tree, which is not proved here; the node `y`
may be the root, which is regrafting onto the root edge of the planted tree. -/
def SPRNeighborhood (T : RootedBinTree V) (v : V) : Set (RootedBinTree V) :=
  {T' | (T.parent v).isSome ∧ ∃ y, ¬ T.Le y v ∧ T'.parent = sprParent T v y}

/-- `SPRTrees T` is the union of `SPRNeighborhood T v` over the non-root nodes `v`. It is `SPR_T`
once every `sprParent T v y` with `y` outside `T_v` is shown to be a tree, which is not proved here.
-/
def SPRTrees (T : RootedBinTree V) : Set (RootedBinTree V) :=
  {T' | ∃ v, T' ∈ SPRNeighborhood T v}

end SPR

/-! ### The duplication--loss cost -/

section Cost

variable {G S : Type*} [Fintype G] [Fintype S]

/-- The label set `Le(G)` of the gene tree: the species labelling its leaves. -/
def labelSet (TG : RootedBinTree G) (lab : G → S) : Set S :=
  lab '' {x | TG.IsLeaf x}

/-- `w` is a vertex of the leaf-induced subtree `S[L]`: a leaf of `S` in `L`, or an internal vertex
of `S` with a leaf of `L` below each of its children. The leaf-induced subtree is the minimal
subtree with leaf set `L` after suppressing its non-root vertices of degree two. -/
def IsInduced (TS : RootedBinTree S) (L : Set S) (w : S) : Prop :=
  (TS.IsLeaf w ∧ w ∈ L) ∨
    (¬ TS.IsLeaf w ∧ ∀ c ∈ TS.children w, ∃ l ∈ L, TS.IsLeaf l ∧ TS.Le l c)

open Classical in
/-- The distance `d_{S'}(x, y)` between a vertex `y` of `S' = S[L]` and a vertex `x` above it: the
number of edges of `S'` on the path from `y` up to `x`, that is, one less than the number of
vertices of `S'` on that path. -/
noncomputable def inducedDist (TS : RootedBinTree S) (L : Set S) (x y : S) : ℕ :=
  (Finset.univ.filter fun w => TS.Le y w ∧ TS.Le w x ∧ IsInduced TS L w).card - 1

open Classical in
/-- The duplications `Dup(G, S)` of Definition 3, for the mapping `M`: the internal vertices `g` of
the gene tree with `M g ∈ M (Ch g)`. -/
noncomputable def dupSet (TG : RootedBinTree G) (M : G → S) : Finset G :=
  Finset.univ.filter fun g => ¬ TG.IsLeaf g ∧ ∃ c ∈ TG.children g, M c = M g

open Classical in
/-- The number of losses `Loss(G, S, g)` at an internal vertex `g` of Definition 4, for the mapping
`M`: zero if `g` and both its children map to the same vertex, and otherwise
`∑_{g' ∈ Ch g} |d_{S'}(M g, M g') - 1|`, with `S' = S[Le(G)]`. -/
noncomputable def nodeLoss (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S)
    (M : G → S) (g : G) : ℕ :=
  if ∀ c ∈ TG.children g, M c = M g then 0
  else ∑ c ∈ TG.children g,
    Int.natAbs ((inducedDist TS (labelSet TG lab) (M g) (M c) : ℤ) - 1)

open Classical in
/-- The number of losses `Loss(G, S) = ∑_{g internal} Loss(G, S, g)` of Definition 4 for the
mapping `M`. -/
noncomputable def totalLoss (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S)
    (M : G → S) : ℕ :=
  ∑ g ∈ Finset.univ.filter (fun g => ¬ TG.IsLeaf g), nodeLoss TG TS lab M g

/-- The duplication--loss cost `Δ(G, S) = |Dup(G, S)| + Loss(G, S)` of Definition 5 for the mapping
`M`. -/
noncomputable def dlCost (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S)
    (M : G → S) : ℕ :=
  (dupSet TG M).card + totalLoss TG TS lab M

open Classical in
/-- The LCA mapping `M_{G,S}` of Definition 1, as the mapping `M` with `IsLCAReconciliation`
(`TG TS lab M`) when there is one (it is unique), and the constant map to the root of `S`
otherwise. -/
noncomputable def lcaMap (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S) : G → S :=
  if h : ∃ M, IsLCAReconciliation TG TS lab M then h.choose else fun _ => TS.root

/-- The LCA reconciliation is unique: two mappings `M`, `M'` with `IsLCAReconciliation` agree. -/
theorem isLCAReconciliation_unique {TG : RootedBinTree G} {TS : RootedBinTree S} {lab : G → S}
    {M M' : G → S} (h : IsLCAReconciliation TG TS lab M) (h' : IsLCAReconciliation TG TS lab M') :
    M = M' := by
  funext u
  refine descendants_induction TG (fun u => M u = M' u) ?_ u
  intro u ih
  by_cases hu : TG.IsLeaf u
  · rw [h.1 u hu, h'.1 u hu]
  · have h1 : TS.Le (M u) (M' u) :=
      (h.2 u hu).2 (M' u) fun c hc => by rw [ih c hc]; exact (h'.2 u hu).1 c hc
    have h2 : TS.Le (M' u) (M u) :=
      (h'.2 u hu).2 (M u) fun c hc => by rw [← ih c hc]; exact (h.2 u hu).1 c hc
    exact le_antisymm TS h1 h2

/-- If `M` is the LCA reconciliation, then `lcaMap` is `M`. -/
theorem lcaMap_eq {TG : RootedBinTree G} {TS : RootedBinTree S} {lab : G → S} {M : G → S}
    (h : IsLCAReconciliation TG TS lab M) : lcaMap TG TS lab = M := by
  classical
  have hex : ∃ M, IsLCAReconciliation TG TS lab M := ⟨M, h⟩
  simp only [lcaMap, hex, ↓reduceDIte]
  exact isLCAReconciliation_unique (Classical.choose_spec hex) h

/-- A gene tree for the species set `S`: a rooted binary tree whose leaves are labelled by
species. -/
structure GeneTree (S : Type*) [Fintype S] where
  /-- The vertices of the gene tree. -/
  V : Type
  [fintype : Fintype V]
  /-- The tree structure. -/
  tree : RootedBinTree V
  /-- The species labelling each leaf (the value at an internal vertex is not used). -/
  lab : V → S

attribute [instance] GeneTree.fintype

/-- The duplication--loss cost `Δ(G, S)` of the gene tree `G` with respect to the species tree
`TS`, through its LCA mapping. -/
noncomputable def GeneTree.cost {S : Type*} [Fintype S] (g : GeneTree S) (TS : RootedBinTree S) :
    ℕ :=
  dlCost g.tree TS g.lab (lcaMap g.tree TS g.lab)

/-- The duplication--loss cost `Δ(𝒢, S) = ∑_{G ∈ 𝒢} Δ(G, S)` of a collection `𝒢` of gene trees. -/
noncomputable def collectionCost {S : Type*} [Fintype S] {ι : Type*} [Fintype ι]
    (𝒢 : ι → GeneTree S) (TS : RootedBinTree S) : ℕ :=
  ∑ i, (𝒢 i).cost TS

/-- `TS` is a species tree for the collection `𝒢`: the leaves of every gene tree are labelled by
leaves of `TS`, and every leaf of `TS` labels a leaf of some gene tree (so `Le(S)` is the union of
the label sets). -/
def IsSpeciesTreeFor {S : Type*} [Fintype S] {ι : Type*} (𝒢 : ι → GeneTree S)
    (TS : RootedBinTree S) : Prop :=
  (∀ i x, (𝒢 i).tree.IsLeaf x → TS.IsLeaf ((𝒢 i).lab x)) ∧
    ∀ s, TS.IsLeaf s → ∃ i x, (𝒢 i).tree.IsLeaf x ∧ (𝒢 i).lab x = s

/-- `T` solves the SPR-Restricted Scoring problem (Problem 3) for `(𝒢, TS, v)`: it lies in
`SPRNeighborhood TS v` and has the least duplication--loss cost there. The paper's standing
assumption that `Le(S)` is the union of the label sets, so that `TS` is a species tree for `𝒢`, is
`IsSpeciesTreeFor 𝒢 TS`; it is not part of this predicate. -/
def IsSPRRestrictedScoringSolution {S : Type*} [Fintype S] {ι : Type*} [Fintype ι]
    (𝒢 : ι → GeneTree S) (TS : RootedBinTree S) (v : S) (T : RootedBinTree S) : Prop :=
  T ∈ SPRNeighborhood TS v ∧
    ∀ T' ∈ SPRNeighborhood TS v, collectionCost 𝒢 T ≤ collectionCost 𝒢 T'

/-- `T` solves the SPR-Scoring problem (Problem 2) for `(𝒢, TS)`: it lies in `SPRTrees TS` and has
the least duplication--loss cost there. The paper's standing assumption that `Le(S)` is the union of
the label sets, so that `TS` is a species tree for `𝒢`, is `IsSpeciesTreeFor 𝒢 TS`; it is not part
of this predicate. -/
def IsSPRScoringSolution {S : Type*} [Fintype S] {ι : Type*} [Fintype ι]
    (𝒢 : ι → GeneTree S) (TS : RootedBinTree S) (T : RootedBinTree S) : Prop :=
  T ∈ SPRTrees TS ∧ ∀ T' ∈ SPRTrees TS, collectionCost 𝒢 T ≤ collectionCost 𝒢 T'

end Cost

end Domains.Biology.ComputationalBiology.SPRLocalSearch
