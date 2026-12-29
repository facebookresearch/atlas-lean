/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree

/-!
# Greedy min-cut partitioning of a tree with branch lengths

A rooted binary tree with branch lengths (`Cslib.Bioinformatics.Phylogenetics.BranchLengthTree`) is
cut into clusters by removing a set `C` of edges: the clusters are the nonempty sets of leaves of
the tree in the connected components that remain. The min-cut partitioning problem asks for the
fewest clusters such that every cluster satisfies a heterogeneity bound `α ≥ 0`: its diameter,
the largest path length between two of its leaves, is at most `α` (max-diameter), or the total
branch length of the subtree it spans is at most `α` (sum-length). The greedy algorithm visits
the internal nodes from the leaves up; at a node whose two sides would form a cluster that is too
heterogeneous, it cuts the edge to the side whose connected part reaches farther. This module
proves that, for every `α ≥ 0`, the greedy cut solves the max-diameter problem on rooted binary
trees, and the sum-length problem on rooted binary trees with nonnegative branch lengths.

## Main definitions

* `leafPositions T`, `edgeWeight T s`: the leaves of `T`, as positions, and its branch lengths.
* `pathLength T p q`: the path length between two leaves.
* `clusters T C`: the clustering defined by the cut set `C`.
* `IsMaxDiameterFeasible T α C`, `IsSumLengthFeasible T α C`: every cluster meets the bound `α`.
* `greedyCut α combine T`: the greedy algorithm, with `combine = max` for the max-diameter
  problem and `combine = (· + ·)` for the sum-length problem.

## Main results

* `maxDiameter_greedyCut_optimal`: for `α ≥ 0`, the greedy cut solves the max-diameter problem,
  leaves a leaf connected to the root, and among the optimal cut sets that leave a leaf connected
  to the root, minimizes the distance from the root to the farthest leaf connected to it.
* `sumLength_greedyCut_optimal`: for `α ≥ 0` and nonnegative branch lengths, the greedy cut solves
  the sum-length problem.

## Implementation notes

* Positions are lists of booleans read from the root (`false` for the left subtree). An edge is
  recorded by the position of its lower end, so a cut set is a finite set of positions; the
  position `[]` of the root and positions that are not nodes play no role.
* Two leaves are in the same cluster (`SameCluster`) when no edge of `C` lies on the path between
  them; `clusters T C` is the set of these classes, the admissible clustering of the source
  defined by `C`.
* The theorems concern rooted binary trees (`BranchLengthTree`), on which the source's Algorithm 1
  runs: a rooting `T_o` of a tree `T` at a node `o`. The source's Corollary 1 and its sum-length
  subsection state the results for unrooted trees; they are not stated here.
* Distances between leaves of a cluster are path lengths in the tree.
* The sum-length cost of a set of leaves is the total length of the edges on the paths between
  them, the edges of the subtree they span.
* The max-diameter results hold for real branch lengths of any sign; the sum-length results
  assume nonnegative branch lengths.

## References

* [M. Balaban, N. Moshiri, U. Mai, X. Jia and S. Mirarab, *TreeCluster: Clustering biological
  sequences using phylogenetic trees* (Materials and methods: Problem definition with
  Definitions 1–3; Algorithm 1, Theorem 1 and Corollary 1; Linear solution for the
  Sum-length min-cut partitioning problem)][balaban2019treecluster]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.TreeClusterPartitioning

open Cslib.Bioinformatics.Phylogenetics

variable {Lf : Type*}

/-- **Leaf positions.** A position in a rooted binary tree is a list of booleans read from the root:
$\mathtt{false}$ steps into the left subtree and $\mathtt{true}$ into the right one. For a rooted
binary tree $T$ with branch lengths, `leafPositions T` is the set $L$ of the positions of its
leaves; the position of a leaf is the list of steps from the root to it, and distinct leaves have
distinct positions.

Source: introduced here, for the leaf set $L$ of [M. Balaban, N. Moshiri, U. Mai, X. Jia and S.
Mirarab, *TreeCluster: Clustering biological sequences using phylogenetic trees* (Materials and
methods, Problem definition)][balaban2019treecluster]. -/
def leafPositions : BranchLengthTree Lf → Finset (List Bool)
  | .leaf _ => {[]}
  | .node _ l _ r => (leafPositions l).map ⟨List.cons false, List.cons_injective⟩ ∪
      (leafPositions r).map ⟨List.cons true, List.cons_injective⟩

/-- **Branch lengths by position.** Every edge of a rooted binary tree $T$ joins a node to its
parent and is recorded by the position $s$ of that node. For such a position, `edgeWeight T s` is
the length $w(e)$ of the edge $e$; it is $0$ for the root, whose position is the empty list, and
for lists that are not positions of nodes of $T$.

Source: introduced here, for the edge weights $w$ of [M. Balaban, N. Moshiri, U. Mai, X. Jia and S.
Mirarab, *TreeCluster: Clustering biological sequences using phylogenetic trees* (Materials and
methods, Problem definition)][balaban2019treecluster]. -/
def edgeWeight : BranchLengthTree Lf → List Bool → ℝ
  | .node a _ _ _, [false] => a
  | .node _ _ b _, [true] => b
  | .node _ l _ _, false :: s => edgeWeight l s
  | .node _ _ _ r, true :: s => edgeWeight r s
  | _, _ => 0

/-- **Leaves in the same cluster.** For a set $C$ of edges of a rooted binary tree, each recorded by
the position of its lower end, the leaves at the positions $p$ and $q$ lie in the same cluster when
no edge of $C$ is on the path between them: every position in $C$ is a prefix of both $p$ and $q$
or of neither.

Source: introduced here, for the connected components after the edges of $C$ are removed in [M.
Balaban, N. Moshiri, U. Mai, X. Jia and S. Mirarab, *TreeCluster: Clustering biological sequences
using phylogenetic trees* (Materials and methods, Problem definition)][balaban2019treecluster]. -/
def SameCluster (C : Finset (List Bool)) (p q : List Bool) : Prop :=
  ∀ s ∈ C, (s <+: p ↔ s <+: q)

instance instDecidableSameCluster (C : Finset (List Bool)) (p q : List Bool) :
    Decidable (SameCluster C p q) := by
  unfold SameCluster; infer_instance

/-- **The edges of a path.** For the positions $p$ and $q$ of two nodes of a rooted binary tree,
`pathEdges p q` is the set of the edges on the path between them, each recorded by the position of
its lower end: the positions that are a prefix of exactly one of $p$ and $q$.

Source: introduced here. -/
def pathEdges (p q : List Bool) : Finset (List Bool) :=
  (p.inits ++ q.inits).toFinset.filter fun s => ¬ (s <+: p ↔ s <+: q)

/-- **Path length.** For a rooted binary tree $T$ with branch lengths and the positions $p$ and $q$
of two of its nodes, `pathLength T p q` is the path length

$$
d(p, q) = \sum_{e} w(e)
$$

over the edges $e$ of the path between them, written $d_T(u, v)$ in the source.

Source: [M. Balaban, N. Moshiri, U. Mai, X. Jia and S. Mirarab, *TreeCluster: Clustering biological
sequences using phylogenetic trees* (Materials and methods, Problem definition: the path length
between two leaves)][balaban2019treecluster]. -/
noncomputable def pathLength (T : BranchLengthTree Lf) (p q : List Bool) : ℝ :=
  ∑ s ∈ pathEdges p q, edgeWeight T s

private theorem pathEdges_cons_cons (b : Bool) (p q : List Bool) :
    pathEdges (b :: p) (b :: q) = (pathEdges p q).map ⟨List.cons b, List.cons_injective⟩ := by
  ext s
  simp only [pathEdges, Finset.mem_filter, List.mem_toFinset, List.mem_append, List.mem_inits,
    Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hs, hne⟩
    cases s with
    | nil => simp at hne
    | cons c s =>
      simp only [List.cons_prefix_cons] at hs hne
      refine ⟨s, ⟨?_, ?_⟩, ?_⟩
      · rcases hs with h | h <;> [exact Or.inl h.2; exact Or.inr h.2]
      · intro h
        apply hne
        constructor <;> rintro ⟨rfl, h'⟩ <;> [exact ⟨rfl, h.1 h'⟩; exact ⟨rfl, h.2 h'⟩]
      · rcases hs with h | h <;> rw [h.1]
  · rintro ⟨s, ⟨hs, hne⟩, rfl⟩
    simp only [List.cons_prefix_cons, true_and]
    exact ⟨hs, hne⟩

private theorem nil_not_mem_pathEdges (p q : List Bool) : [] ∉ pathEdges p q := by
  rw [pathEdges, Finset.mem_filter]
  exact fun h => h.2 ⟨fun _ => List.nil_prefix, fun _ => List.nil_prefix⟩

-- The cut positions inside the subtree of the child `b`, as positions of that subtree.
private noncomputable def below (b : Bool) (C : Finset (List Bool)) : Finset (List Bool) :=
  C.preimage (List.cons b) List.cons_injective.injOn

@[simp] private theorem mem_below {b : Bool} {C : Finset (List Bool)} {s : List Bool} :
    s ∈ below b C ↔ b :: s ∈ C := by
  simp [below]

private theorem sameCluster_cons_cons {C : Finset (List Bool)} {b : Bool} {p q : List Bool} :
    SameCluster C (b :: p) (b :: q) ↔ SameCluster (below b C) p q := by
  constructor
  · intro h s hs
    simpa [List.cons_prefix_cons] using h _ (mem_below.1 hs)
  · intro h s hs
    rcases s with _ | ⟨c, s⟩
    · simp
    · by_cases hc : c = b
      · subst hc
        simpa [List.cons_prefix_cons] using h s (mem_below.2 hs)
      · simp [List.cons_prefix_cons, hc]

/-- **Connected to the root.** For a set $C$ of edges of a rooted binary tree, each recorded by the
position of its lower end, the leaf at the position $p$ is connected to the root when no edge of
$C$ is on the path from the root to it: no position in $C$ other than the root is a prefix of $p$.

Source: introduced here. -/
def RootConnected (C : Finset (List Bool)) (p : List Bool) : Prop :=
  ∀ s ∈ C, s ≠ [] → ¬ s <+: p

instance instDecidableRootConnected (C : Finset (List Bool)) (p : List Bool) :
    Decidable (RootConnected C p) := by
  unfold RootConnected; infer_instance

private theorem rootConnected_cons {C : Finset (List Bool)} {b : Bool} {p : List Bool} :
    RootConnected C (b :: p) ↔ [b] ∉ C ∧ RootConnected (below b C) p := by
  constructor
  · intro h
    refine ⟨fun hb => h _ hb (by simp) (by simp), fun s hs hne hsp => ?_⟩
    exact h _ (mem_below.1 hs) (by simp) (by simpa [List.cons_prefix_cons] using hsp)
  · rintro ⟨hb, h⟩ s hs hne hsp
    rcases s with _ | ⟨c, s⟩
    · exact hne rfl
    · rw [List.cons_prefix_cons] at hsp
      obtain ⟨rfl, hsp⟩ := hsp
      rcases s with _ | ⟨d, s⟩
      · exact hb hs
      · exact h _ (mem_below.2 hs) (by simp) hsp

private theorem sameCluster_false_true {C : Finset (List Bool)} {p q : List Bool} :
    SameCluster C (false :: p) (true :: q) ↔
      RootConnected C (false :: p) ∧ RootConnected C (true :: q) := by
  constructor
  · intro h
    refine ⟨fun s hs hne hsp => ?_, fun s hs hne hsq => ?_⟩
    · have := (h s hs).1 hsp
      rcases s with _ | ⟨c, s⟩
      · exact hne rfl
      · rw [List.cons_prefix_cons] at hsp this
        exact absurd (hsp.1.symm.trans this.1) (by decide)
    · have := (h s hs).2 hsq
      rcases s with _ | ⟨c, s⟩
      · exact hne rfl
      · rw [List.cons_prefix_cons] at hsq this
        exact absurd (hsq.1.symm.trans this.1) (by decide)
  · rintro ⟨hp, hq⟩ s hs
    rcases s with _ | ⟨c, s⟩
    · simp
    · constructor
      · intro h; exact absurd h (hp _ hs (by simp))
      · intro h; exact absurd h (hq _ hs (by simp))

private theorem pathEdges_nil_left
    (p : List Bool) : pathEdges [] p = p.inits.toFinset.erase [] := by
  ext s
  simp only [pathEdges, Finset.mem_filter, List.mem_toFinset, List.mem_append, List.mem_inits,
    List.prefix_nil, Finset.mem_erase]
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨fun hs => hne ⟨fun _ => hs ▸ List.nil_prefix, fun _ => hs⟩, ?_⟩
    rcases h with h | h
    · exact h ▸ List.nil_prefix
    · exact h
  · rintro ⟨hne, h⟩
    exact ⟨Or.inr h, fun hiff => hne (hiff.2 h)⟩

private theorem edgeWeight_node_cons (a b : ℝ) (l r : BranchLengthTree Lf) (c : Bool)
    {s : List Bool}
    (hs : s ≠ []) :
    edgeWeight (.node a l b r) (c :: s) = edgeWeight (if c then r else l) s := by
  rcases s with _ | ⟨d, s⟩
  · exact absurd rfl hs
  · cases c <;> simp [edgeWeight]

private theorem pathLength_cons_cons (a b : ℝ) (l r : BranchLengthTree Lf) (c : Bool)
    (p q : List Bool) :
    pathLength (.node a l b r) (c :: p) (c :: q) = pathLength (if c then r else l) p q := by
  rw [pathLength, pathEdges_cons_cons, Finset.sum_map, pathLength]
  refine Finset.sum_congr rfl fun s hs => ?_
  exact edgeWeight_node_cons a b l r c (fun h => nil_not_mem_pathEdges p q (h ▸ hs))

private theorem pathEdges_nil_cons (c : Bool) (p : List Bool) :
    pathEdges [] (c :: p) =
      insert [c] ((pathEdges [] p).map ⟨List.cons c, List.cons_injective⟩) := by
  ext s
  simp only [pathEdges_nil_left, Finset.mem_erase, List.mem_toFinset, List.mem_inits,
    Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hne, h⟩
    rcases s with _ | ⟨d, s⟩
    · exact absurd rfl hne
    · rw [List.cons_prefix_cons] at h
      obtain ⟨rfl, h⟩ := h
      rcases s with _ | ⟨e, s⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e :: s, ⟨by simp, h⟩, rfl⟩
  · rintro (rfl | ⟨s, ⟨hne, h⟩, rfl⟩)
    · exact ⟨by simp, by simp [List.cons_prefix_cons]⟩
    · exact ⟨by simp, by simpa [List.cons_prefix_cons] using h⟩

private theorem pathEdges_false_true (p q : List Bool) :
    pathEdges (false :: p) (true :: q) = pathEdges [] (false :: p) ∪ pathEdges [] (true :: q) := by
  ext s
  simp only [pathEdges, Finset.mem_filter, List.mem_toFinset, List.mem_append, List.mem_inits,
    Finset.mem_union, List.prefix_nil]
  rcases s with _ | ⟨d, s⟩
  · simp
  · cases d <;> simp [List.cons_prefix_cons]

private theorem pathLength_nil_cons (a b : ℝ) (l r : BranchLengthTree Lf) (c : Bool)
    (p : List Bool) :
    pathLength (.node a l b r) [] (c :: p) =
      (if c then b else a) + pathLength (if c then r else l) [] p := by
  rw [pathLength, pathEdges_nil_cons, Finset.sum_insert, Finset.sum_map, pathLength]
  · congr 1
    · cases c <;> simp [edgeWeight]
    · refine Finset.sum_congr rfl fun s hs => ?_
      exact edgeWeight_node_cons a b l r c (fun h => nil_not_mem_pathEdges [] p (h ▸ hs))
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro s hs h
    rw [List.cons.injEq] at h
    exact nil_not_mem_pathEdges [] p (h.2 ▸ hs)

private theorem pathLength_false_true (a b : ℝ) (l r : BranchLengthTree Lf) (p q : List Bool) :
    pathLength (.node a l b r) (false :: p) (true :: q) =
      (a + pathLength l [] p) + (b + pathLength r [] q) := by
  have hdisj : Disjoint (pathEdges [] (false :: p)) (pathEdges [] (true :: q)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [pathEdges_nil_left, Finset.mem_erase, List.mem_toFinset, List.mem_inits] at h1 h2
    rcases s with _ | ⟨d, s⟩
    · exact h1.1 rfl
    · rw [List.cons_prefix_cons] at h1 h2
      exact absurd (h1.2.1.symm.trans h2.2.1) (by decide)
  rw [pathLength, pathEdges_false_true, Finset.sum_union hdisj, ← pathLength, ← pathLength,
    pathLength_nil_cons, pathLength_nil_cons]
  simp

/-! ### Clusters -/

private theorem sameCluster_refl (C : Finset (List Bool)) (p : List Bool) : SameCluster C p p :=
  fun s _ => Iff.refl (s <+: p)

private theorem SameCluster.symm {C : Finset (List Bool)} {p q : List Bool}
    (h : SameCluster C p q) :
    SameCluster C q p := fun s hs => (h s hs).symm

private theorem SameCluster.trans {C : Finset (List Bool)} {p q r : List Bool}
    (h : SameCluster C p q)
    (h' : SameCluster C q r) : SameCluster C p r := fun s hs => (h s hs).trans (h' s hs)

private theorem sameCluster_of_rootConnected {C : Finset (List Bool)} {p q : List Bool}
    (hp : RootConnected C p) (hq : RootConnected C q) : SameCluster C p q := by
  intro s hs
  by_cases hne : s = []
  · subst hne; exact ⟨fun _ => List.nil_prefix, fun _ => List.nil_prefix⟩
  · exact ⟨fun h => absurd h (hp s hs hne), fun h => absurd h (hq s hs hne)⟩

/-- **The clustering of a cut set.** For a rooted binary tree $T$ and a set $C$ of its edges, each
recorded by the position of its lower end, `clusters T C` is the clustering $\{L_1, \dots, L_N\}$
of the leaf set $L$ defined by $C$: its clusters are the classes of leaves in the same cluster
(`SameCluster`), the nonempty sets of leaves of $T$ in the connected components of $T$ with the
edges of $C$ removed; a component that contains no leaf of $T$ gives no cluster.
Such clusterings are the admissible clusterings, and the number $N$ of its clusters is
`(clusters T C).card`.

Source: [M. Balaban, N. Moshiri, U. Mai, X. Jia and S. Mirarab, *TreeCluster: Clustering biological
sequences using phylogenetic trees* (Materials and methods, Problem definition: admissible
clusterings)][balaban2019treecluster]. -/
def clusters (T : BranchLengthTree Lf) (C : Finset (List Bool)) : Finset (Finset (List Bool)) :=
  (leafPositions T).image fun p => (leafPositions T).filter (SameCluster C p)

private theorem filter_sameCluster_eq_iff {L C : Finset (List Bool)} {p q : List Bool}
    (hq : q ∈ L) :
    L.filter (SameCluster C p) = L.filter (SameCluster C q) ↔ SameCluster C p q := by
  constructor
  · intro h
    have : q ∈ L.filter (SameCluster C p) := h ▸ Finset.mem_filter.2 ⟨hq, sameCluster_refl C q⟩
    exact (Finset.mem_filter.1 this).2
  · intro h
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hz, hpz⟩ => ⟨hz, h.symm.trans hpz⟩, fun ⟨hz, hqz⟩ => ⟨hz, h.trans hqz⟩⟩

private theorem card_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {s : Finset α}
    {f : α → β} {g : α → γ} (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  classical
  have h1 : ((s.image fun x => (f x, g x)).image Prod.fst) = s.image f := by
    rw [Finset.image_image]; rfl
  have h2 : ((s.image fun x => (f x, g x)).image Prod.snd) = s.image g := by
    rw [Finset.image_image]; rfl
  have inj1 : Set.InjOn Prod.fst (↑(s.image fun x => (f x, g x)) : Set (β × γ)) := by
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    exact Prod.ext huv ((h x hx y hy).1 huv)
  have inj2 : Set.InjOn Prod.snd (↑(s.image fun x => (f x, g x)) : Set (β × γ)) := by
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    exact Prod.ext ((h x hx y hy).2 huv) huv
  rw [← h1, ← h2, Finset.card_image_of_injOn inj1, Finset.card_image_of_injOn inj2]

private theorem card_clusters_node (a b : ℝ) (l r : BranchLengthTree Lf) (C : Finset (List Bool)) :
    (clusters (.node a l b r) C).card +
        (if (∃ p ∈ leafPositions l, RootConnected C (false :: p)) ∧
            (∃ q ∈ leafPositions r, RootConnected C (true :: q)) then 1 else 0) =
      (clusters l (below false C)).card + (clusters r (below true C)).card := by
  classical
  set L := leafPositions (.node a l b r) with hLdef
  set cls : List Bool → Finset (List Bool) := fun p => L.filter (SameCluster C p) with hcls
  have hmemL : ∀ c (p : List Bool), (c = false → p ∈ leafPositions l) →
      (c = true → p ∈ leafPositions r) → c :: p ∈ L := by
    intro c p hl hr
    cases c
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (hl rfl))
    · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (hr rfl))
  have hmemF : ∀ p ∈ leafPositions l, false :: p ∈ L := fun p hp =>
    hmemL false p (fun _ => hp) (fun h => absurd h (by decide))
  have hmemT : ∀ q ∈ leafPositions r, true :: q ∈ L := fun q hq =>
    hmemL true q (fun h => absurd h (by decide)) (fun _ => hq)
  set A := (leafPositions l).image fun p => cls (false :: p) with hA
  set B := (leafPositions r).image fun q => cls (true :: q) with hB
  have hcl : clusters (.node a l b r) C = A ∪ B := by
    rw [clusters, ← hLdef]
    change L.image cls = A ∪ B
    rw [hLdef, leafPositions, Finset.image_union, Finset.map_eq_image, Finset.map_eq_image,
      Finset.image_image, Finset.image_image]
    rfl
  have hAcard : A.card = (clusters l (below false C)).card := by
    rw [hA, clusters]
    refine card_image_eq_of_iff fun x hx y hy => ?_
    rw [filter_sameCluster_eq_iff (hmemF y hy), filter_sameCluster_eq_iff hy,
      sameCluster_cons_cons]
  have hBcard : B.card = (clusters r (below true C)).card := by
    rw [hB, clusters]
    refine card_image_eq_of_iff fun x hx y hy => ?_
    rw [filter_sameCluster_eq_iff (hmemT y hy), filter_sameCluster_eq_iff hy,
      sameCluster_cons_cons]
  -- A cluster shared by both sides contains root-connected leaves of both sides.
  have hshared : ∀ S ∈ A ∩ B, ∃ p ∈ leafPositions l, ∃ q ∈ leafPositions r,
      S = cls (false :: p) ∧ RootConnected C (false :: p) ∧ RootConnected C (true :: q) := by
    intro S hS
    obtain ⟨hSA, hSB⟩ := Finset.mem_inter.1 hS
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hSA
    obtain ⟨q, hq, hpq⟩ := Finset.mem_image.1 hSB
    have := (filter_sameCluster_eq_iff (hmemF p hp)).1 hpq
    exact ⟨p, hp, q, hq, rfl, sameCluster_false_true.1 this.symm⟩
  have hinter : (A ∩ B).card = if (∃ p ∈ leafPositions l, RootConnected C (false :: p)) ∧
      (∃ q ∈ leafPositions r, RootConnected C (true :: q)) then 1 else 0 := by
    split_ifs with hM
    · obtain ⟨⟨p₀, hp₀, hc₀⟩, ⟨q₀, hq₀, hd₀⟩⟩ := hM
      rw [Finset.card_eq_one]
      refine ⟨cls (false :: p₀), Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
      · refine Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ hp₀, Finset.mem_image.2 ⟨q₀, hq₀, ?_⟩⟩
        exact (filter_sameCluster_eq_iff (hmemF p₀ hp₀)).2
          (sameCluster_of_rootConnected hd₀ hc₀)
      · intro S hS
        obtain ⟨p, hp, q, hq, rfl, hcp, -⟩ := hshared S hS
        exact (filter_sameCluster_eq_iff (hmemF p₀ hp₀)).2 (sameCluster_of_rootConnected hcp hc₀)
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨p, hp, q, hq, -, hcp, hcq⟩ := hshared S hS
      exact hM ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩
  rw [hcl, ← hinter, Finset.card_union_add_card_inter, hAcard, hBcard]

private theorem pathEdges_comm (p q : List Bool) : pathEdges p q = pathEdges q p := by
  ext s
  simp only [pathEdges, Finset.mem_filter, List.mem_toFinset, List.mem_append]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, fun h => h2 h.symm⟩

private theorem pathLength_comm (T : BranchLengthTree Lf)
    (p q : List Bool) : pathLength T p q = pathLength T q p := by
  rw [pathLength, pathLength, pathEdges_comm]

private theorem pathLength_self (T : BranchLengthTree Lf) (p : List Bool) :
    pathLength T p p = 0 := by
  have : pathEdges p p = ∅ := by
    ext s; simp [pathEdges]
  rw [pathLength, this, Finset.sum_empty]

/-- **Clusters of diameter at most α.** For a rooted binary tree $T$ with branch lengths, a real
number $\alpha$ and a set $C$ of edges of $T$, every cluster $S$ of the clustering defined by $C$
(`clusters`) has diameter at most $\alpha$:

$$
f_T(S) = \max_{u, v \in S} d(u, v) \le \alpha .
$$

The max-diameter min-cut partitioning problem asks for such a set $C$ with the fewest clusters.

Source: [M. Balaban, N. Moshiri, U. Mai, X. Jia and S. Mirarab, *TreeCluster: Clustering biological
sequences using phylogenetic trees* (Materials and methods, Problem definition: Definitions 1 and
2)][balaban2019treecluster]. -/
def IsMaxDiameterFeasible (T : BranchLengthTree Lf) (α : ℝ) (C : Finset (List Bool)) : Prop :=
  ∀ S ∈ clusters T C, ∀ p ∈ S, ∀ q ∈ S, pathLength T p q ≤ α

private theorem isMaxDiameterFeasible_iff (T : BranchLengthTree Lf) (α : ℝ) (C : Finset
    (List Bool)) :
    IsMaxDiameterFeasible T α C ↔ ∀ p ∈ leafPositions T, ∀ q ∈ leafPositions T,
      SameCluster C p q → pathLength T p q ≤ α := by
  constructor
  · intro h p hp q hq hpq
    exact h _ (Finset.mem_image_of_mem _ hp) p (Finset.mem_filter.2 ⟨hp, sameCluster_refl C p⟩)
      q (Finset.mem_filter.2 ⟨hq, hpq⟩)
  · intro h S hS p hpS q hqS
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨hp, hxp⟩ := Finset.mem_filter.1 hpS
    obtain ⟨hq, hxq⟩ := Finset.mem_filter.1 hqS
    exact h p hp q hq (hxp.symm.trans hxq)

private theorem isMaxDiameterFeasible_node (a b : ℝ) (l r : BranchLengthTree Lf) (α : ℝ)
    (C : Finset (List Bool)) :
    IsMaxDiameterFeasible (.node a l b r) α C ↔
      IsMaxDiameterFeasible l α (below false C) ∧ IsMaxDiameterFeasible r α (below true C) ∧
        ∀ p ∈ leafPositions l, ∀ q ∈ leafPositions r, RootConnected C (false :: p) →
          RootConnected C (true :: q) → (a + pathLength l [] p) + (b + pathLength r [] q) ≤ α := by
  simp only [isMaxDiameterFeasible_iff, leafPositions, Finset.mem_union, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro h
    refine ⟨fun p hp q hq hpq => ?_, fun p hp q hq hpq => ?_, fun p hp q hq hcp hcq => ?_⟩
    · have := h _ (Or.inl ⟨p, hp, rfl⟩) _ (Or.inl ⟨q, hq, rfl⟩) (sameCluster_cons_cons.2 hpq)
      rwa [pathLength_cons_cons] at this
    · have := h _ (Or.inr ⟨p, hp, rfl⟩) _ (Or.inr ⟨q, hq, rfl⟩) (sameCluster_cons_cons.2 hpq)
      rwa [pathLength_cons_cons] at this
    · have := h _ (Or.inl ⟨p, hp, rfl⟩) _ (Or.inr ⟨q, hq, rfl⟩)
        (sameCluster_false_true.2 ⟨hcp, hcq⟩)
      rwa [pathLength_false_true] at this
  · rintro ⟨hl, hr, hlr⟩ x hx y hy hxy
    rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases hy with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [pathLength_cons_cons]; exact hl p hp q hq (sameCluster_cons_cons.1 hxy)
    · rw [pathLength_false_true]
      obtain ⟨hcp, hcq⟩ := sameCluster_false_true.1 hxy
      exact hlr p hp q hq hcp hcq
    · rw [pathLength_comm, pathLength_false_true]
      obtain ⟨hcq, hcp⟩ := sameCluster_false_true.1 hxy.symm
      exact hlr q hq p hp hcq hcp
    · rw [pathLength_cons_cons]; exact hr p hp q hq (sameCluster_cons_cons.1 hxy)

/-! ### The greedy algorithm -/

/-- **The greedy cut.** For a threshold $\alpha$, a function `combine` and a rooted binary tree $T$
with branch lengths, `greedyCut α combine T` is a pair $(C, B)$ of a set $C$ of edges and a real
number $B$, computed from the leaves up. A leaf gives $(\emptyset, 0)$. At a node $u$ with children
$u_l$, $u_r$ on edges of lengths $w_l$, $w_r$, whose subtrees give $(C_l, B(u_l))$ and
$(C_r, B(u_r))$, let $x = B(u_l) + w_l$ and $y = B(u_r) + w_r$:

* if $x + y \le \alpha$, then $C = C_l \cup C_r$ and $B(u) = \mathrm{combine}(x, y)$;
* if $x + y > \alpha$ and $x \le y$, the edge $(u, u_r)$ is cut as well and $B(u) = x$;
* if $x + y > \alpha$ and $x > y$, the edge $(u, u_l)$ is cut as well and $B(u) = y$.

So the edge to the child with the larger value is cut, and the right one on a tie. With
$\mathrm{combine} = \max$ this is the source's algorithm for the max-diameter problem, where $B(u)$
is the distance from $u$ to the farthest leaf still connected to it; with
$\mathrm{combine} = +$ it is the algorithm for the sum-length problem, where $B(u)$ is the total
length of the edges below $u$ still connected to it.

Source: [M. Balaban, N. Moshiri, U. Mai, X. Jia and S. Mirarab, *TreeCluster: Clustering biological
sequences using phylogenetic trees* (Materials and methods: Algorithm 1, and Linear solution for the
Sum-length min-cut partitioning problem)][balaban2019treecluster]. -/
noncomputable def greedyCut (α : ℝ) (combine : ℝ → ℝ → ℝ) :
    BranchLengthTree Lf → Finset (List Bool) × ℝ
  | .leaf _ => (∅, 0)
  | .node a l b r =>
    let x := (greedyCut α combine l).2 + a
    let y := (greedyCut α combine r).2 + b
    let C := (greedyCut α combine l).1.map ⟨List.cons false, List.cons_injective⟩ ∪
      (greedyCut α combine r).1.map ⟨List.cons true, List.cons_injective⟩
    if x + y ≤ α then (C, combine x y)
    else if x ≤ y then (insert [true] C, x) else (insert [false] C, y)

private theorem below_union_map (G H : Finset (List Bool)) :
    below false (G.map ⟨List.cons false, List.cons_injective⟩ ∪
        H.map ⟨List.cons true, List.cons_injective⟩) = G ∧
      below true (G.map ⟨List.cons false, List.cons_injective⟩ ∪
        H.map ⟨List.cons true, List.cons_injective⟩) = H := by
  constructor <;> ext s <;> simp

private theorem below_insert (b c : Bool) (X : Finset (List Bool)) :
    below b (insert [c] X) = if b = c then insert [] (below b X) else below b X := by
  ext s
  split_ifs with h
  · subst h; rcases s with _ | ⟨d, s⟩ <;> simp
  · rcases s with _ | ⟨d, s⟩ <;> simp [h]

private theorem sameCluster_insert_nil {C : Finset (List Bool)} {p q : List Bool} :
    SameCluster (insert [] C) p q ↔ SameCluster C p q := by
  constructor
  · intro h s hs; exact h s (Finset.mem_insert_of_mem hs)
  · intro h s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ⟨fun _ => List.nil_prefix, fun _ => List.nil_prefix⟩
    · exact h s hs

private theorem rootConnected_insert_nil {C : Finset (List Bool)} {p : List Bool} :
    RootConnected (insert [] C) p ↔ RootConnected C p := by
  constructor
  · intro h s hs; exact h s (Finset.mem_insert_of_mem hs)
  · intro h s hs hne
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact absurd rfl hne
    · exact h s hs hne

private theorem clusters_insert_nil (T : BranchLengthTree Lf) (C : Finset (List Bool)) :
    clusters T (insert [] C) = clusters T C := by
  simp only [clusters]
  congr 1
  funext p
  congr 1
  funext q
  exact propext sameCluster_insert_nil

private theorem isMaxDiameterFeasible_insert_nil (T : BranchLengthTree Lf) (α : ℝ)
    (C : Finset (List Bool)) :
    IsMaxDiameterFeasible T α (insert [] C) ↔ IsMaxDiameterFeasible T α C := by
  rw [IsMaxDiameterFeasible, IsMaxDiameterFeasible, clusters_insert_nil]

private theorem nil_not_mem_greedyCut (α : ℝ) (combine : ℝ → ℝ → ℝ) (T : BranchLengthTree Lf) :
    [] ∉ (greedyCut α combine T).1 := by
  match T with
  | .leaf _ => exact Finset.notMem_empty _
  | .node a l b r =>
    simp only [greedyCut]
    split_ifs <;> simp

private theorem mem_leafPositions_node {a b : ℝ} {l r : BranchLengthTree Lf} {x : List Bool} :
    x ∈ leafPositions (.node a l b r) ↔
      (∃ p ∈ leafPositions l, x = false :: p) ∨ (∃ q ∈ leafPositions r, x = true :: q) := by
  simp only [leafPositions, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩

-- The max-diameter greedy, by induction on the tree: its cut set is feasible, its value is the
-- largest distance from the root to a leaf connected to it, no feasible cut set has fewer
-- clusters, and every feasible cut set with as many clusters, some leaf of which is connected to
-- the root, reaches at least as far.
private theorem greedyMax_spec (α : ℝ) (hα : 0 ≤ α) (T : BranchLengthTree Lf) :
    IsMaxDiameterFeasible T α (greedyCut α max T).1 ∧
    (∀ p ∈ leafPositions T, RootConnected (greedyCut α max T).1 p →
      pathLength T [] p ≤ (greedyCut α max T).2) ∧
    (∃ p ∈ leafPositions T, RootConnected (greedyCut α max T).1 p ∧
      pathLength T [] p = (greedyCut α max T).2) ∧
    (∀ C, IsMaxDiameterFeasible T α C →
      (clusters T (greedyCut α max T).1).card ≤ (clusters T C).card) ∧
    (∀ C, IsMaxDiameterFeasible T α C →
      (clusters T C).card = (clusters T (greedyCut α max T).1).card →
      (∃ p ∈ leafPositions T, RootConnected C p) →
      ∃ p ∈ leafPositions T, RootConnected C p ∧ (greedyCut α max T).2 ≤ pathLength T [] p) := by
  induction T with
  | leaf x =>
    have hL : leafPositions (.leaf x : BranchLengthTree Lf) = {[]} := rfl
    have hG : greedyCut α max (.leaf x : BranchLengthTree Lf) = (∅, 0) := rfl
    have hd : pathLength (.leaf x : BranchLengthTree Lf) [] [] = 0 := pathLength_self _ _
    have hcard : ∀ C, (clusters (.leaf x : BranchLengthTree Lf) C).card = 1 := by
      intro C; simp [clusters, hL]
    rw [hG, hL]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isMaxDiameterFeasible_iff, hL]
      intro p hp q hq _
      rw [Finset.mem_singleton] at hp hq
      subst hp hq
      rw [hd]
      exact hα
    · intro p hp _
      rw [Finset.mem_singleton] at hp
      subst hp
      rw [hd]
    · exact ⟨[], Finset.mem_singleton_self _, fun s hs => absurd hs (Finset.notMem_empty s), hd⟩
    · intro C _
      rw [hcard, hcard]
    · rintro C - - ⟨p, hp, hcp⟩
      rw [Finset.mem_singleton] at hp
      subst hp
      exact ⟨[], Finset.mem_singleton_self _, hcp, by rw [hd]⟩
  | node a l b r ihl ihr =>
    obtain ⟨hFl, hBl, ⟨pl, hpl, hcpl, hdpl⟩, hNl, hLl⟩ := ihl
    obtain ⟨hFr, hBr, ⟨pr, hpr, hcpr, hdpr⟩, hNr, hLr⟩ := ihr
    set Gl := (greedyCut α max l).1 with hGl
    set βl := (greedyCut α max l).2 with hβl
    set Gr := (greedyCut α max r).1 with hGr
    set βr := (greedyCut α max r).2 with hβr
    set C0 := Gl.map ⟨List.cons false, List.cons_injective⟩ ∪
      Gr.map ⟨List.cons true, List.cons_injective⟩ with hC0
    have hnl : [] ∉ Gl := nil_not_mem_greedyCut α max l
    have hnr : [] ∉ Gr := nil_not_mem_greedyCut α max r
    have hbl : below false C0 = Gl := (below_union_map Gl Gr).1
    have hbr : below true C0 = Gr := (below_union_map Gl Gr).2
    have hf0 : [false] ∉ C0 := by simp [hC0, hnl]
    have ht0 : [true] ∉ C0 := by simp [hC0, hnr]
    have hgreedy : greedyCut α max (.node a l b r) =
        if βl + a + (βr + b) ≤ α then (C0, max (βl + a) (βr + b))
        else if βl + a ≤ βr + b then (insert [true] C0, βl + a)
        else (insert [false] C0, βr + b) := rfl
    -- Facts about an arbitrary cut set.
    have hcardC := fun C => card_clusters_node a b l r C
    have hdl : ∀ p, pathLength (.node a l b r) [] (false :: p) = a + pathLength l [] p := by
      intro p
      rw [pathLength_nil_cons]; simp
    have hdr : ∀ q, pathLength (.node a l b r) [] (true :: q) = b + pathLength r [] q := fun q => by
      rw [pathLength_nil_cons]; simp
    rw [hgreedy]
    split_ifs with h1 h2 <;> dsimp only
    · -- The two sides merge.
      have hcl0 : ∀ p, RootConnected C0 (false :: p) ↔ RootConnected Gl p := fun p => by
        rw [rootConnected_cons, hbl]; simp [hf0]
      have hcr0 : ∀ q, RootConnected C0 (true :: q) ↔ RootConnected Gr q := fun q => by
        rw [rootConnected_cons, hbr]; simp [ht0]
      have hN0 : (clusters (.node a l b r) C0).card + 1 =
          (clusters l Gl).card + (clusters r Gr).card := by
        have hM0 : (∃ p ∈ leafPositions l, RootConnected C0 (false :: p)) ∧
            (∃ q ∈ leafPositions r, RootConnected C0 (true :: q)) :=
          ⟨⟨pl, hpl, (hcl0 pl).2 hcpl⟩, ⟨pr, hpr, (hcr0 pr).2 hcpr⟩⟩
        have := hcardC C0
        rw [hbl, hbr] at this
        simpa only [hM0, and_self, ↓reduceIte] using this
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [isMaxDiameterFeasible_node, hbl, hbr]
        refine ⟨hFl, hFr, fun p hp q hq hcp hcq => ?_⟩
        have h1' := hBl p hp ((hcl0 p).1 hcp)
        have h2' := hBr q hq ((hcr0 q).1 hcq)
        linarith
      · intro x hx hcx
        rcases mem_leafPositions_node.1 hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
        · rw [hdl]
          have := hBl p hp ((hcl0 p).1 hcx)
          exact le_max_of_le_left (by linarith)
        · rw [hdr]
          have := hBr q hq ((hcr0 q).1 hcx)
          exact le_max_of_le_right (by linarith)
      · rcases le_total (βr + b) (βl + a) with hle | hle
        · refine ⟨false :: pl, mem_leafPositions_node.2 (Or.inl ⟨pl, hpl, rfl⟩), (hcl0 pl).2 hcpl,
            ?_⟩
          rw [hdl, hdpl, max_eq_left hle]
          ring
        · refine ⟨true :: pr, mem_leafPositions_node.2 (Or.inr ⟨pr, hpr, rfl⟩), (hcr0 pr).2 hcpr,
            ?_⟩
          rw [hdr, hdpr, max_eq_right hle]
          ring
      · intro C hC
        obtain ⟨hCl, hCr, -⟩ := (isMaxDiameterFeasible_node a b l r α C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have := hcardC C
        split_ifs at this <;> omega
      · intro C hC hNC hconn
        obtain ⟨hCl, hCr, -⟩ := (isMaxDiameterFeasible_node a b l r α C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have hcC := hcardC C
        split_ifs at hcC with hM
        · obtain ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hM
          have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
          have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
          rw [rootConnected_cons] at hcp hcq
          obtain ⟨p', hp', hcp', hdp'⟩ := hLl _ hCl hEl ⟨p, hp, hcp.2⟩
          obtain ⟨q', hq', hcq', hdq'⟩ := hLr _ hCr hEr ⟨q, hq, hcq.2⟩
          rcases le_total (βr + b) (βl + a) with hle | hle
          · refine ⟨false :: p', mem_leafPositions_node.2 (Or.inl ⟨p', hp', rfl⟩),
              rootConnected_cons.2 ⟨hcp.1, hcp'⟩, ?_⟩
            rw [hdl, max_eq_left hle]
            linarith
          · refine ⟨true :: q', mem_leafPositions_node.2 (Or.inr ⟨q', hq', rfl⟩),
              rootConnected_cons.2 ⟨hcq.1, hcq'⟩, ?_⟩
            rw [hdr, max_eq_right hle]
            linarith
        · omega
    · -- Cut the right edge.
      have hGb1 : below false (insert [true] C0) = Gl := by rw [below_insert]; simp [hbl]
      have hGb2 : below true (insert [true] C0) = insert [] Gr := by rw [below_insert]; simp [hbr]
      have hcl1 : ∀ p, RootConnected (insert [true] C0) (false :: p) ↔ RootConnected Gl p :=
        fun p => by rw [rootConnected_cons, hGb1]; simp [hf0]
      have hcr1 : ∀ q, ¬ RootConnected (insert [true] C0) (true :: q) := fun q h => by
        rw [rootConnected_cons] at h; exact h.1 (Finset.mem_insert_self _ _)
      have hN1 : (clusters (.node a l b r) (insert [true] C0)).card =
          (clusters l Gl).card + (clusters r Gr).card := by
        have := hcardC (insert [true] C0)
        rw [hGb1, hGb2, clusters_insert_nil] at this
        have hM : ¬ ((∃ p ∈ leafPositions l, RootConnected (insert [true] C0) (false :: p)) ∧
            (∃ q ∈ leafPositions r, RootConnected (insert [true] C0) (true :: q))) :=
          fun ⟨_, ⟨q, _, hq⟩⟩ => hcr1 q hq
        simpa only [hM, ↓reduceIte, add_zero] using this
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [isMaxDiameterFeasible_node, hGb1, hGb2, isMaxDiameterFeasible_insert_nil]
        exact ⟨hFl, hFr, fun p _ q _ _ hcq => absurd hcq (hcr1 q)⟩
      · intro x hx hcx
        rcases mem_leafPositions_node.1 hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
        · rw [hdl]
          have := hBl p hp ((hcl1 p).1 hcx)
          linarith
        · exact absurd hcx (hcr1 q)
      · exact ⟨false :: pl, mem_leafPositions_node.2 (Or.inl ⟨pl, hpl, rfl⟩), (hcl1 pl).2 hcpl,
          by rw [hdl, hdpl]; ring⟩
      · intro C hC
        obtain ⟨hCl, hCr, hClr⟩ := (isMaxDiameterFeasible_node a b l r α C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have hcC := hcardC C
        rw [hN1]
        split_ifs at hcC with hM
        · by_contra hlt
          have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
          have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
          obtain ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hM
          rw [rootConnected_cons] at hcp hcq
          obtain ⟨p', hp', hcp', hdp'⟩ := hLl _ hCl hEl ⟨p, hp, hcp.2⟩
          obtain ⟨q', hq', hcq', hdq'⟩ := hLr _ hCr hEr ⟨q, hq, hcq.2⟩
          have := hClr p' hp' q' hq' (rootConnected_cons.2 ⟨hcp.1, hcp'⟩)
            (rootConnected_cons.2 ⟨hcq.1, hcq'⟩)
          exact h1 (by linarith)
        · omega
      · intro C hC hNC hconn
        obtain ⟨hCl, hCr, hClr⟩ := (isMaxDiameterFeasible_node a b l r α C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have hcC := hcardC C
        rw [hN1] at hNC
        split_ifs at hcC with hM
        · obtain ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hM
          rw [rootConnected_cons] at hcp hcq
          by_cases hEl : (clusters l (below false C)).card = (clusters l Gl).card
          · obtain ⟨p', hp', hcp', hdp'⟩ := hLl _ hCl hEl ⟨p, hp, hcp.2⟩
            exact ⟨false :: p', mem_leafPositions_node.2 (Or.inl ⟨p', hp', rfl⟩),
              rootConnected_cons.2 ⟨hcp.1, hcp'⟩, by rw [hdl]; linarith⟩
          · have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
            obtain ⟨q', hq', hcq', hdq'⟩ := hLr _ hCr hEr ⟨q, hq, hcq.2⟩
            exact ⟨true :: q', mem_leafPositions_node.2 (Or.inr ⟨q', hq', rfl⟩),
              rootConnected_cons.2 ⟨hcq.1, hcq'⟩, by rw [hdr]; linarith⟩
        · have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
          have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
          obtain ⟨x, hx, hcx⟩ := hconn
          rcases mem_leafPositions_node.1 hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
          · rw [rootConnected_cons] at hcx
            obtain ⟨p', hp', hcp', hdp'⟩ := hLl _ hCl hEl ⟨p, hp, hcx.2⟩
            exact ⟨false :: p', mem_leafPositions_node.2 (Or.inl ⟨p', hp', rfl⟩),
              rootConnected_cons.2 ⟨hcx.1, hcp'⟩, by rw [hdl]; linarith⟩
          · rw [rootConnected_cons] at hcx
            obtain ⟨q', hq', hcq', hdq'⟩ := hLr _ hCr hEr ⟨q, hq, hcx.2⟩
            exact ⟨true :: q', mem_leafPositions_node.2 (Or.inr ⟨q', hq', rfl⟩),
              rootConnected_cons.2 ⟨hcx.1, hcq'⟩, by rw [hdr]; linarith⟩
    · -- Cut the left edge.
      have hGb1 : below false (insert [false] C0) = insert [] Gl := by
        rw [below_insert]; simp [hbl]
      have hGb2 : below true (insert [false] C0) = Gr := by rw [below_insert]; simp [hbr]
      have hcl1 : ∀ p, ¬ RootConnected (insert [false] C0) (false :: p) := fun p h => by
        rw [rootConnected_cons] at h; exact h.1 (Finset.mem_insert_self _ _)
      have hcr1 : ∀ q, RootConnected (insert [false] C0) (true :: q) ↔ RootConnected Gr q :=
        fun q => by rw [rootConnected_cons, hGb2]; simp [ht0]
      have hN1 : (clusters (.node a l b r) (insert [false] C0)).card =
          (clusters l Gl).card + (clusters r Gr).card := by
        have := hcardC (insert [false] C0)
        rw [hGb1, hGb2, clusters_insert_nil] at this
        have hM : ¬ ((∃ p ∈ leafPositions l, RootConnected (insert [false] C0) (false :: p)) ∧
            (∃ q ∈ leafPositions r, RootConnected (insert [false] C0) (true :: q))) :=
          fun ⟨⟨p, _, hp⟩, _⟩ => hcl1 p hp
        simpa only [hM, ↓reduceIte, add_zero] using this
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [isMaxDiameterFeasible_node, hGb1, hGb2, isMaxDiameterFeasible_insert_nil]
        exact ⟨hFl, hFr, fun p _ q _ hcp _ => absurd hcp (hcl1 p)⟩
      · intro x hx hcx
        rcases mem_leafPositions_node.1 hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
        · exact absurd hcx (hcl1 p)
        · rw [hdr]
          have := hBr q hq ((hcr1 q).1 hcx)
          linarith
      · exact ⟨true :: pr, mem_leafPositions_node.2 (Or.inr ⟨pr, hpr, rfl⟩), (hcr1 pr).2 hcpr,
          by rw [hdr, hdpr]; ring⟩
      · intro C hC
        obtain ⟨hCl, hCr, hClr⟩ := (isMaxDiameterFeasible_node a b l r α C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have hcC := hcardC C
        rw [hN1]
        split_ifs at hcC with hM
        · by_contra hlt
          have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
          have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
          obtain ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hM
          rw [rootConnected_cons] at hcp hcq
          obtain ⟨p', hp', hcp', hdp'⟩ := hLl _ hCl hEl ⟨p, hp, hcp.2⟩
          obtain ⟨q', hq', hcq', hdq'⟩ := hLr _ hCr hEr ⟨q, hq, hcq.2⟩
          have := hClr p' hp' q' hq' (rootConnected_cons.2 ⟨hcp.1, hcp'⟩)
            (rootConnected_cons.2 ⟨hcq.1, hcq'⟩)
          exact h1 (by linarith)
        · omega
      · intro C hC hNC hconn
        obtain ⟨hCl, hCr, hClr⟩ := (isMaxDiameterFeasible_node a b l r α C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have hcC := hcardC C
        rw [hN1] at hNC
        split_ifs at hcC with hM
        · obtain ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hM
          rw [rootConnected_cons] at hcp hcq
          by_cases hEr : (clusters r (below true C)).card = (clusters r Gr).card
          · obtain ⟨q', hq', hcq', hdq'⟩ := hLr _ hCr hEr ⟨q, hq, hcq.2⟩
            exact ⟨true :: q', mem_leafPositions_node.2 (Or.inr ⟨q', hq', rfl⟩),
              rootConnected_cons.2 ⟨hcq.1, hcq'⟩, by rw [hdr]; linarith⟩
          · have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
            obtain ⟨p', hp', hcp', hdp'⟩ := hLl _ hCl hEl ⟨p, hp, hcp.2⟩
            exact ⟨false :: p', mem_leafPositions_node.2 (Or.inl ⟨p', hp', rfl⟩),
              rootConnected_cons.2 ⟨hcp.1, hcp'⟩, by rw [hdl]; push Not at h2; linarith⟩
        · have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
          have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
          obtain ⟨x, hx, hcx⟩ := hconn
          rcases mem_leafPositions_node.1 hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
          · rw [rootConnected_cons] at hcx
            obtain ⟨p', hp', hcp', hdp'⟩ := hLl _ hCl hEl ⟨p, hp, hcx.2⟩
            exact ⟨false :: p', mem_leafPositions_node.2 (Or.inl ⟨p', hp', rfl⟩),
              rootConnected_cons.2 ⟨hcx.1, hcp'⟩, by rw [hdl]; push Not at h2; linarith⟩
          · rw [rootConnected_cons] at hcx
            obtain ⟨q', hq', hcq', hdq'⟩ := hLr _ hCr hEr ⟨q, hq, hcx.2⟩
            exact ⟨true :: q', mem_leafPositions_node.2 (Or.inr ⟨q', hq', rfl⟩),
              rootConnected_cons.2 ⟨hcx.1, hcq'⟩, by rw [hdr]; linarith⟩

/-! ### Sum-length -/

private theorem pathEdges_subset
    (p q : List Bool) : pathEdges p q ⊆ pathEdges [] p ∪ pathEdges [] q := by
  intro s hs
  simp only [pathEdges, Finset.mem_filter, List.mem_toFinset, List.mem_append,
    List.mem_inits] at hs
  simp only [Finset.mem_union, pathEdges_nil_left, Finset.mem_erase, List.mem_toFinset,
    List.mem_inits]
  have hne : s ≠ [] := by
    rintro rfl
    exact hs.2 ⟨fun _ => List.nil_prefix, fun _ => List.nil_prefix⟩
  rcases hs.1 with h | h
  · exact Or.inl ⟨hne, h⟩
  · exact Or.inr ⟨hne, h⟩

/-- **The edges spanned by a set of leaves.** For a set $S$ of positions of leaves of a rooted
binary tree, `spanEdges S` is the set of the edges on the paths between leaves of $S$: the edges
of the subtree that $S$ spans.

Source: introduced here. -/
def spanEdges (S : Finset (List Bool)) : Finset (List Bool) :=
  S.biUnion fun p => S.biUnion fun q => pathEdges p q

/-- **Total branch length of a cluster.** For a rooted binary tree $T$ with branch lengths and a
set $S$ of positions of its leaves, `spanLength T S` is the total length

$$
f_T(S) = \sum_{e} w(e)
$$

of the edges $e$ of the subtree spanned by $S$ (`spanEdges`).

Source: [M. Balaban, N. Moshiri, U. Mai, X. Jia and S. Mirarab, *TreeCluster: Clustering biological
sequences using phylogenetic trees* (Materials and methods, Problem definition: Definition
3)][balaban2019treecluster]. -/
noncomputable def spanLength (T : BranchLengthTree Lf) (S : Finset (List Bool)) : ℝ :=
  ∑ s ∈ spanEdges S, edgeWeight T s

-- The total length of the edges on the paths from the root to the leaves connected to it.
private noncomputable def reach (T : BranchLengthTree Lf) (C : Finset (List Bool)) : ℝ :=
  ∑ s ∈ ((leafPositions T).filter (RootConnected C)).biUnion (pathEdges []), edgeWeight T s

private theorem edgeWeight_node_false (a b : ℝ) (l r : BranchLengthTree Lf) {s : List Bool}
    (hs : s ≠ []) : edgeWeight (.node a l b r) (false :: s) = edgeWeight l s :=
  edgeWeight_node_cons a b l r false hs

private theorem edgeWeight_node_true (a b : ℝ) (l r : BranchLengthTree Lf) {s : List Bool}
    (hs : s ≠ []) : edgeWeight (.node a l b r) (true :: s) = edgeWeight r s :=
  edgeWeight_node_cons a b l r true hs

private theorem nil_not_mem_biUnion_pathEdges (S : Finset (List Bool)) :
    [] ∉ S.biUnion (pathEdges []) := by
  simp [nil_not_mem_pathEdges]

-- The root paths of the leaves of one side, shifted.
private theorem biUnion_pathEdges_cons (c : Bool) (S : Finset (List Bool)) (hS : S.Nonempty) :
    (S.map ⟨List.cons c, List.cons_injective⟩).biUnion (pathEdges []) =
      insert [c] ((S.biUnion (pathEdges [])).map ⟨List.cons c, List.cons_injective⟩) := by
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_insert]
  constructor
  · rintro ⟨x, ⟨p, hp, rfl⟩, hs⟩
    rw [pathEdges_nil_cons, Finset.mem_insert, Finset.mem_map] at hs
    rcases hs with rfl | ⟨t, ht, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, ⟨p, hp, ht⟩, rfl⟩
  · rintro (rfl | ⟨t, ⟨p, hp, ht⟩, rfl⟩)
    · obtain ⟨p, hp⟩ := hS
      exact ⟨c :: p, ⟨p, hp, rfl⟩, by rw [pathEdges_nil_cons]; exact Finset.mem_insert_self _ _⟩
    · exact ⟨c :: p, ⟨p, hp, rfl⟩, by
        rw [pathEdges_nil_cons]; exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ht)⟩

private theorem sum_shift (a b : ℝ) (l r : BranchLengthTree Lf) (c : Bool) (S : Finset (List Bool))
    (hS : [] ∉ S) :
    ∑ s ∈ S.map ⟨List.cons c, List.cons_injective⟩, edgeWeight (.node a l b r) s =
      ∑ s ∈ S, edgeWeight (if c then r else l) s := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun s hs =>
    edgeWeight_node_cons a b l r c (fun h => hS (h ▸ hs))

private theorem reach_node (a b : ℝ) (l r : BranchLengthTree Lf) (C : Finset (List Bool)) :
    reach (.node a l b r) C =
      (if ∃ p ∈ leafPositions l, RootConnected C (false :: p) then
          a + reach l (below false C) else 0) +
        (if ∃ q ∈ leafPositions r, RootConnected C (true :: q) then
          b + reach r (below true C) else 0) := by
  classical
  -- The root-connected leaves of the two sides.
  have hfilter : (leafPositions (.node a l b r)).filter (RootConnected C) =
      ((leafPositions l).filter fun p => RootConnected C (false :: p)).map
          ⟨List.cons false, List.cons_injective⟩ ∪
        ((leafPositions r).filter fun q => RootConnected C (true :: q)).map
          ⟨List.cons true, List.cons_injective⟩ := by
    rw [leafPositions, Finset.filter_union, Finset.filter_map, Finset.filter_map]
    rfl
  have hside : ∀ (c : Bool) (L : Finset (List Bool)),
      (L.filter fun p => RootConnected C (c :: p)) =
        if [c] ∈ C then ∅ else L.filter (RootConnected (below c C)) := by
    intro c L
    split_ifs with h
    · ext p; simp [rootConnected_cons, h]
    · ext p; simp [rootConnected_cons, h]
  -- Every root-path edge of a leaf below the child `c` starts with `c`.
  have hhead : ∀ (c : Bool) (S : Finset (List Bool)) (s : List Bool),
      s ∈ (S.map ⟨List.cons c, List.cons_injective⟩).biUnion (pathEdges []) → s.head? = some c := by
    intro c S s hs
    obtain ⟨x, hx, hs⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hx
    change s ∈ pathEdges [] (c :: p) at hs
    rw [pathEdges_nil_cons, Finset.mem_insert, Finset.mem_map] at hs
    rcases hs with rfl | ⟨t, -, rfl⟩ <;> rfl
  -- The part of one side.
  have hpart : ∀ (c : Bool) (L : Finset (List Bool)) (w : ℝ) (t : BranchLengthTree Lf),
      edgeWeight (.node a l b r) [c] = w →
      (∀ s, s ≠ [] → edgeWeight (.node a l b r) (c :: s) = edgeWeight t s) →
      (∑ s ∈ ((L.filter fun p => RootConnected C (c :: p)).map
          ⟨List.cons c, List.cons_injective⟩).biUnion (pathEdges []),
          edgeWeight (.node a l b r) s) =
        if ∃ p ∈ L, RootConnected C (c :: p) then
          w + ∑ s ∈ (L.filter (RootConnected (below c C))).biUnion (pathEdges []), edgeWeight t s
        else 0 := by
    intro c L w t hw ht
    by_cases hL : ∃ p ∈ L, RootConnected C (c :: p)
    · rw [ite_eq_left hL]
      obtain ⟨p, hp, hcp⟩ := hL
      have hF : (L.filter fun p => RootConnected C (c :: p)) =
          L.filter (RootConnected (below c C)) := by
        rw [hside, ite_eq_right (rootConnected_cons.1 hcp).1]
      have hne : (L.filter (RootConnected (below c C))).Nonempty :=
        ⟨p, Finset.mem_filter.2 ⟨hp, (rootConnected_cons.1 hcp).2⟩⟩
      have hnotmem : [c] ∉ ((L.filter (RootConnected (below c C))).biUnion (pathEdges [])).map
          ⟨List.cons c, List.cons_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro t' ht' h
        rw [List.cons.injEq] at h
        exact nil_not_mem_biUnion_pathEdges _ (h.2 ▸ ht')
      rw [hF, biUnion_pathEdges_cons c _ hne, Finset.sum_insert hnotmem, hw, Finset.sum_map]
      congr 1
      exact Finset.sum_congr rfl fun s hs =>
        ht s (fun h => nil_not_mem_biUnion_pathEdges _ (h ▸ hs))
    · rw [ite_eq_right hL]
      have : (L.filter fun p => RootConnected C (c :: p)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact fun p hp hcp => hL ⟨p, hp, hcp⟩
      rw [this]
      simp
  rw [reach, hfilter, Finset.union_biUnion, Finset.sum_union]
  · rw [hpart false _ a l (by simp [edgeWeight]) (fun s hs => edgeWeight_node_false a b l r hs),
      hpart true _ b r (by simp [edgeWeight]) (fun s hs => edgeWeight_node_true a b l r hs)]
    rfl
  · rw [Finset.disjoint_left]
    intro s h1 h2
    have := (hhead false _ s h1).symm.trans (hhead true _ s h2)
    simp at this

private theorem rootConnected_of_sameCluster {C : Finset (List Bool)} {p q : List Bool}
    (hp : RootConnected C p) (hpq : SameCluster C p q) : RootConnected C q :=
  fun s hs hne hsq => hp s hs hne ((hpq s hs).2 hsq)

private theorem filter_sameCluster_of_rootConnected {L C : Finset (List Bool)} {p : List Bool}
    (hp : RootConnected C p) : L.filter (SameCluster C p) = L.filter (RootConnected C) := by
  ext q
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hq, hpq⟩ => ⟨hq, rootConnected_of_sameCluster hp hpq⟩,
    fun ⟨hq, hcq⟩ => ⟨hq, sameCluster_of_rootConnected hp hcq⟩⟩

private theorem nil_not_mem_spanEdges (S : Finset (List Bool)) : [] ∉ spanEdges S := by
  simp [spanEdges, nil_not_mem_pathEdges]

private theorem spanEdges_map (c : Bool) (S : Finset (List Bool)) :
    spanEdges (S.map ⟨List.cons c, List.cons_injective⟩) =
      (spanEdges S).map ⟨List.cons c, List.cons_injective⟩ := by
  ext s
  simp only [spanEdges, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hs⟩
    rw [pathEdges_cons_cons, Finset.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨t, ⟨p, hp, q, hq, ht⟩, rfl⟩
  · rintro ⟨t, ⟨p, hp, q, hq, ht⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, by
      rw [pathEdges_cons_cons]; exact Finset.mem_map_of_mem _ ht⟩

private theorem spanLength_map (a b : ℝ) (l r : BranchLengthTree Lf) (c : Bool) (S : Finset
    (List Bool)) :
    spanLength (.node a l b r) (S.map ⟨List.cons c, List.cons_injective⟩) =
      spanLength (if c then r else l) S := by
  rw [spanLength, spanEdges_map, sum_shift a b l r c _ (nil_not_mem_spanEdges S), spanLength]

private theorem spanLength_mono {T : BranchLengthTree Lf} (hw : ∀ s, 0 ≤ edgeWeight T s)
    {S S' : Finset (List Bool)} (h : S ⊆ S') : spanLength T S ≤ spanLength T S' := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => hw s
  intro s hs
  simp only [spanEdges, Finset.mem_biUnion] at hs ⊢
  obtain ⟨p, hp, q, hq, hs⟩ := hs
  exact ⟨p, h hp, q, h hq, hs⟩

-- The subtree spanned by leaves on both sides of the root is made of their root paths.
private theorem spanEdges_eq_biUnion {S : Finset (List Bool)} {p q : List Bool}
    (hp : false :: p ∈ S)
    (hq : true :: q ∈ S) : spanEdges S = S.biUnion (pathEdges []) := by
  ext s
  simp only [spanEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, y, hy, hs⟩
    rcases Finset.mem_union.1 (pathEdges_subset x y hs) with h | h
    · exact ⟨x, hx, h⟩
    · exact ⟨y, hy, h⟩
  · rintro ⟨x, hx, hs⟩
    rcases x with _ | ⟨c, x⟩
    · exact absurd hs (by simp [pathEdges])
    · cases c
      · exact ⟨false :: x, hx, true :: q, hq, by
          rw [pathEdges_false_true]; exact Finset.mem_union_left _ hs⟩
      · exact ⟨false :: p, hp, true :: x, hx, by
          rw [pathEdges_false_true]; exact Finset.mem_union_right _ hs⟩

/-- **Clusters of total branch length at most α.** For a rooted binary tree $T$ with branch
lengths, a real number $\alpha$ and a set $C$ of edges of $T$, every cluster $S$ of the clustering
defined by $C$ (`clusters`) has total branch length $f_T(S) \le \alpha$ (`spanLength`). The
sum-length min-cut partitioning problem asks for such a set $C$ with the fewest clusters.

Source: [M. Balaban, N. Moshiri, U. Mai, X. Jia and S. Mirarab, *TreeCluster: Clustering biological
sequences using phylogenetic trees* (Materials and methods, Problem definition: Definitions 1 and
3)][balaban2019treecluster]. -/
def IsSumLengthFeasible (T : BranchLengthTree Lf) (α : ℝ) (C : Finset (List Bool)) : Prop :=
  ∀ S ∈ clusters T C, spanLength T S ≤ α

private theorem isSumLengthFeasible_iff (T : BranchLengthTree Lf) (α : ℝ) (C : Finset (List Bool)) :
    IsSumLengthFeasible T α C ↔ ∀ p ∈ leafPositions T,
      spanLength T ((leafPositions T).filter (SameCluster C p)) ≤ α := by
  constructor
  · exact fun h p hp => h _ (Finset.mem_image_of_mem _ hp)
  · intro h S hS
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hS
    exact h p hp

private theorem isSumLengthFeasible_node (a b : ℝ) (l r : BranchLengthTree Lf) (α : ℝ)
    (hw : ∀ s, 0 ≤ edgeWeight (.node a l b r) s) (C : Finset (List Bool)) :
    IsSumLengthFeasible (.node a l b r) α C ↔
      IsSumLengthFeasible l α (below false C) ∧ IsSumLengthFeasible r α (below true C) ∧
        ((∃ p ∈ leafPositions l, RootConnected C (false :: p)) →
          (∃ q ∈ leafPositions r, RootConnected C (true :: q)) →
          (a + reach l (below false C)) + (b + reach r (below true C)) ≤ α) := by
  classical
  set L := leafPositions (.node a l b r) with hL
  -- The cluster of a root-connected leaf, when both sides reach the root, has the reach as its
  -- length.
  have hmerged : ∀ p ∈ leafPositions l, ∀ q ∈ leafPositions r, RootConnected C (false :: p) →
      RootConnected C (true :: q) →
      spanLength (.node a l b r) (L.filter (RootConnected C)) =
        (a + reach l (below false C)) + (b + reach r (below true C)) := by
    intro p hp q hq hcp hcq
    have hpL : false :: p ∈ L := mem_leafPositions_node.2 (Or.inl ⟨p, hp, rfl⟩)
    have hqL : true :: q ∈ L := mem_leafPositions_node.2 (Or.inr ⟨q, hq, rfl⟩)
    rw [spanLength, spanEdges_eq_biUnion (p := p) (q := q) (Finset.mem_filter.2 ⟨hpL, hcp⟩)
      (Finset.mem_filter.2 ⟨hqL, hcq⟩), ← reach, reach_node,
      ite_eq_left ⟨p, hp, hcp⟩, ite_eq_left ⟨q, hq, hcq⟩]
  -- A cluster of one side sits inside the cluster of the tree.
  have hsub : ∀ (c : Bool) (p : List Bool) (Lc : Finset (List Bool)),
      (c = false → Lc = leafPositions l) → (c = true → Lc = leafPositions r) →
      (Lc.filter (SameCluster (below c C) p)).map ⟨List.cons c, List.cons_injective⟩ ⊆
        L.filter (SameCluster C (c :: p)) := by
    intro c p Lc hl hr x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨hyL, hpy⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨?_, sameCluster_cons_cons.2 hpy⟩
    cases c
    · exact mem_leafPositions_node.2 (Or.inl ⟨y, hl rfl ▸ hyL, rfl⟩)
    · exact mem_leafPositions_node.2 (Or.inr ⟨y, hr rfl ▸ hyL, rfl⟩)
  -- Otherwise the cluster of a leaf is the shifted cluster of its side.
  have hshift : ∀ (c : Bool) (p : List Bool) (Lc : Finset (List Bool)),
      (c = false → Lc = leafPositions l) → (c = true → Lc = leafPositions r) →
      (∀ x ∈ L, SameCluster C (c :: p) x → ∃ y, x = c :: y) →
      L.filter (SameCluster C (c :: p)) =
        (Lc.filter (SameCluster (below c C) p)).map ⟨List.cons c, List.cons_injective⟩ := by
    intro c p Lc hl hr hside
    refine Finset.Subset.antisymm (fun x hx => ?_) (hsub c p Lc hl hr)
    obtain ⟨hxL, hpx⟩ := Finset.mem_filter.1 hx
    obtain ⟨y, rfl⟩ := hside x hxL hpx
    refine Finset.mem_map.2 ⟨y, Finset.mem_filter.2 ⟨?_, sameCluster_cons_cons.1 hpx⟩, rfl⟩
    rcases mem_leafPositions_node.1 hxL with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
    · rw [List.cons.injEq] at hzy
      obtain ⟨rfl, rfl⟩ := hzy
      exact hl rfl ▸ hz
    · rw [List.cons.injEq] at hzy
      obtain ⟨rfl, rfl⟩ := hzy
      exact hr rfl ▸ hz
  rw [isSumLengthFeasible_iff, isSumLengthFeasible_iff, isSumLengthFeasible_iff]
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun q hq => ?_, fun ⟨p, hp, hcp⟩ ⟨q, hq, hcq⟩ => ?_⟩
    · have := h _ (mem_leafPositions_node.2 (Or.inl ⟨p, hp, rfl⟩))
      calc spanLength l ((leafPositions l).filter (SameCluster (below false C) p))
          = spanLength (.node a l b r) (((leafPositions l).filter
              (SameCluster (below false C) p)).map ⟨List.cons false, List.cons_injective⟩) := by
            rw [spanLength_map]; rfl
        _ ≤ _ := spanLength_mono hw (hsub false p _ (fun _ => rfl) (fun h => absurd h (by decide)))
        _ ≤ α := this
    · have := h _ (mem_leafPositions_node.2 (Or.inr ⟨q, hq, rfl⟩))
      calc spanLength r ((leafPositions r).filter (SameCluster (below true C) q))
          = spanLength (.node a l b r) (((leafPositions r).filter
              (SameCluster (below true C) q)).map ⟨List.cons true, List.cons_injective⟩) := by
            rw [spanLength_map]; rfl
        _ ≤ _ := spanLength_mono hw (hsub true q _ (fun h => absurd h (by decide)) (fun _ => rfl))
        _ ≤ α := this
    · have := h _ (mem_leafPositions_node.2 (Or.inl ⟨p, hp, rfl⟩))
      rwa [filter_sameCluster_of_rootConnected hcp, hmerged p hp q hq hcp hcq] at this
  · rintro ⟨hl, hr, hlr⟩ x hx
    by_cases hM : RootConnected C x ∧ (∃ p ∈ leafPositions l, RootConnected C (false :: p)) ∧
        (∃ q ∈ leafPositions r, RootConnected C (true :: q))
    · obtain ⟨hcx, ⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hM
      rw [filter_sameCluster_of_rootConnected hcx, hmerged p hp q hq hcp hcq]
      exact hlr ⟨p, hp, hcp⟩ ⟨q, hq, hcq⟩
    · rcases mem_leafPositions_node.1 hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
      · rw [hshift false p (leafPositions l) (fun _ => rfl) (fun h => absurd h (by decide)) ?_,
          spanLength_map]
        · exact hl p hp
        · intro y hyL hpy
          rcases mem_leafPositions_node.1 hyL with ⟨z, -, rfl⟩ | ⟨z, hz, rfl⟩
          · exact ⟨z, rfl⟩
          · obtain ⟨hcp, hcz⟩ := sameCluster_false_true.1 hpy
            exact absurd ⟨hcp, ⟨p, hp, hcp⟩, ⟨z, hz, hcz⟩⟩ hM
      · rw [hshift true q (leafPositions r) (fun h => absurd h (by decide)) (fun _ => rfl) ?_,
          spanLength_map]
        · exact hr q hq
        · intro y hyL hqy
          rcases mem_leafPositions_node.1 hyL with ⟨z, hz, rfl⟩ | ⟨z, -, rfl⟩
          · obtain ⟨hcz, hcq⟩ := sameCluster_false_true.1 hqy.symm
            exact absurd ⟨hcq, ⟨z, hz, hcz⟩, ⟨q, hq, hcq⟩⟩ hM
          · exact ⟨z, rfl⟩

private theorem reach_nonneg {T : BranchLengthTree Lf} (hw : ∀ s, 0 ≤ edgeWeight T s)
    (C : Finset (List Bool)) : 0 ≤ reach T C :=
  Finset.sum_nonneg fun s _ => hw s

private theorem edgeWeight_nonneg_node {a b : ℝ} {l r : BranchLengthTree Lf}
    (hw : ∀ s, 0 ≤ edgeWeight (.node a l b r) s) :
    0 ≤ a ∧ 0 ≤ b ∧ (∀ s, 0 ≤ edgeWeight l s) ∧ (∀ s, 0 ≤ edgeWeight r s) := by
  refine ⟨by simpa [edgeWeight] using hw [false], by simpa [edgeWeight] using hw [true],
    fun s => ?_, fun s => ?_⟩
  · rcases s with _ | ⟨d, s⟩
    · cases l <;> simp [edgeWeight]
    · simpa [edgeWeight_node_false a b l r (List.cons_ne_nil d s)] using hw (false :: d :: s)
  · rcases s with _ | ⟨d, s⟩
    · cases r <;> simp [edgeWeight]
    · simpa [edgeWeight_node_true a b l r (List.cons_ne_nil d s)] using hw (true :: d :: s)

private theorem isSumLengthFeasible_insert_nil (T : BranchLengthTree Lf) (α : ℝ)
    (C : Finset (List Bool)) :
    IsSumLengthFeasible T α (insert [] C) ↔ IsSumLengthFeasible T α C := by
  rw [IsSumLengthFeasible, IsSumLengthFeasible, clusters_insert_nil]

-- The sum-length greedy, by induction on the tree, as for `greedyMax_spec`.
private theorem greedySum_spec (α : ℝ) (hα : 0 ≤ α) (T : BranchLengthTree Lf)
    (hw : ∀ s, 0 ≤ edgeWeight T s) :
    IsSumLengthFeasible T α (greedyCut α (· + ·) T).1 ∧
    (∃ p ∈ leafPositions T, RootConnected (greedyCut α (· + ·) T).1 p) ∧
    reach T (greedyCut α (· + ·) T).1 = (greedyCut α (· + ·) T).2 ∧
    (∀ C, IsSumLengthFeasible T α C →
      (clusters T (greedyCut α (· + ·) T).1).card ≤ (clusters T C).card) ∧
    (∀ C, IsSumLengthFeasible T α C →
      (clusters T C).card = (clusters T (greedyCut α (· + ·) T).1).card →
      (∃ p ∈ leafPositions T, RootConnected C p) → (greedyCut α (· + ·) T).2 ≤ reach T C) := by
  induction T with
  | leaf x =>
    have hL : leafPositions (.leaf x : BranchLengthTree Lf) = {[]} := rfl
    have hG : greedyCut α (· + ·) (.leaf x : BranchLengthTree Lf) = (∅, 0) := rfl
    have hreach : ∀ C, reach (.leaf x : BranchLengthTree Lf) C = 0 := by
      intro C
      rw [reach, hL]
      refine Finset.sum_eq_zero fun s hs => ?_
      simp [pathEdges] at hs
    have hcard : ∀ C, (clusters (.leaf x : BranchLengthTree Lf) C).card = 1 := by
      intro C; simp [clusters, hL]
    rw [hG]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isSumLengthFeasible_iff, hL]
      intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      have : spanEdges ((({[]} : Finset (List Bool))).filter (SameCluster ∅ [])) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
        simp only [spanEdges, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_singleton] at hs
        obtain ⟨p, ⟨rfl, -⟩, q, ⟨rfl, -⟩, hs⟩ := hs
        simp [pathEdges] at hs
      rw [spanLength, this, Finset.sum_empty]
      exact hα
    · exact ⟨[], by rw [hL]; exact Finset.mem_singleton_self _,
        fun s hs => absurd hs (Finset.notMem_empty s)⟩
    · exact hreach _
    · intro C _
      rw [hcard, hcard]
    · intro C _ _ _
      rw [hreach]
  | node a l b r ihl ihr =>
    obtain ⟨ha, hb, hwl, hwr⟩ := edgeWeight_nonneg_node hw
    obtain ⟨hFl, ⟨pl, hpl, hcpl⟩, hRl, hNl, hLl⟩ := ihl hwl
    obtain ⟨hFr, ⟨pr, hpr, hcpr⟩, hRr, hNr, hLr⟩ := ihr hwr
    set Gl := (greedyCut α (· + ·) l).1 with hGl
    set βl := (greedyCut α (· + ·) l).2 with hβl
    set Gr := (greedyCut α (· + ·) r).1 with hGr
    set βr := (greedyCut α (· + ·) r).2 with hβr
    set C0 := Gl.map ⟨List.cons false, List.cons_injective⟩ ∪
      Gr.map ⟨List.cons true, List.cons_injective⟩ with hC0
    have hnl : [] ∉ Gl := nil_not_mem_greedyCut α (· + ·) l
    have hnr : [] ∉ Gr := nil_not_mem_greedyCut α (· + ·) r
    have hbl : below false C0 = Gl := (below_union_map Gl Gr).1
    have hbr : below true C0 = Gr := (below_union_map Gl Gr).2
    have hf0 : [false] ∉ C0 := by simp [hC0, hnl]
    have ht0 : [true] ∉ C0 := by simp [hC0, hnr]
    have hgreedy : greedyCut α (· + ·) (.node a l b r) =
        if βl + a + (βr + b) ≤ α then (C0, (βl + a) + (βr + b))
        else if βl + a ≤ βr + b then (insert [true] C0, βl + a)
        else (insert [false] C0, βr + b) := rfl
    have hcardC := fun C => card_clusters_node a b l r C
    have hRnl := reach_nonneg hwl
    have hRnr := reach_nonneg hwr
    rw [hgreedy]
    split_ifs with h1 h2 <;> dsimp only
    · -- The two sides merge.
      have hcl0 : ∀ p, RootConnected C0 (false :: p) ↔ RootConnected Gl p := fun p => by
        rw [rootConnected_cons, hbl]; simp [hf0]
      have hcr0 : ∀ q, RootConnected C0 (true :: q) ↔ RootConnected Gr q := fun q => by
        rw [rootConnected_cons, hbr]; simp [ht0]
      have hM0 : (∃ p ∈ leafPositions l, RootConnected C0 (false :: p)) ∧
          (∃ q ∈ leafPositions r, RootConnected C0 (true :: q)) :=
        ⟨⟨pl, hpl, (hcl0 pl).2 hcpl⟩, ⟨pr, hpr, (hcr0 pr).2 hcpr⟩⟩
      have hN0 : (clusters (.node a l b r) C0).card + 1 =
          (clusters l Gl).card + (clusters r Gr).card := by
        have := hcardC C0
        rw [hbl, hbr] at this
        simpa only [hM0, and_self, ↓reduceIte] using this
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [isSumLengthFeasible_node a b l r α hw, hbl, hbr]
        refine ⟨hFl, hFr, fun _ _ => ?_⟩
        rw [hRl, hRr]
        linarith
      · exact ⟨false :: pl, mem_leafPositions_node.2 (Or.inl ⟨pl, hpl, rfl⟩), (hcl0 pl).2 hcpl⟩
      · rw [reach_node, ite_eq_left hM0.1, ite_eq_left hM0.2, hbl, hbr, hRl, hRr]
        ring
      · intro C hC
        obtain ⟨hCl, hCr, -⟩ := (isSumLengthFeasible_node a b l r α hw C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have := hcardC C
        split_ifs at this <;> omega
      · intro C hC hNC _
        obtain ⟨hCl, hCr, -⟩ := (isSumLengthFeasible_node a b l r α hw C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have hcC := hcardC C
        split_ifs at hcC with hM
        · obtain ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hM
          have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
          have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
          have h1' := hLl _ hCl hEl ⟨p, hp, (rootConnected_cons.1 hcp).2⟩
          have h2' := hLr _ hCr hEr ⟨q, hq, (rootConnected_cons.1 hcq).2⟩
          rw [reach_node, ite_eq_left ⟨p, hp, hcp⟩, ite_eq_left ⟨q, hq, hcq⟩]
          linarith
        · omega
    · -- Cut the right edge.
      have hGb1 : below false (insert [true] C0) = Gl := by rw [below_insert]; simp [hbl]
      have hGb2 : below true (insert [true] C0) = insert [] Gr := by rw [below_insert]; simp [hbr]
      have hcl1 : ∀ p, RootConnected (insert [true] C0) (false :: p) ↔ RootConnected Gl p :=
        fun p => by rw [rootConnected_cons, hGb1]; simp [hf0]
      have hcr1 : ∀ q, ¬ RootConnected (insert [true] C0) (true :: q) := fun q h => by
        rw [rootConnected_cons] at h; exact h.1 (Finset.mem_insert_self _ _)
      have hnoR : ¬ ∃ q ∈ leafPositions r, RootConnected (insert [true] C0) (true :: q) :=
        fun ⟨q, _, hq⟩ => hcr1 q hq
      have hN1 : (clusters (.node a l b r) (insert [true] C0)).card =
          (clusters l Gl).card + (clusters r Gr).card := by
        have := hcardC (insert [true] C0)
        rw [hGb1, hGb2, clusters_insert_nil] at this
        have hM : ¬ ((∃ p ∈ leafPositions l, RootConnected (insert [true] C0) (false :: p)) ∧
            (∃ q ∈ leafPositions r, RootConnected (insert [true] C0) (true :: q))) :=
          fun ⟨_, h⟩ => hnoR h
        simpa only [hM, ↓reduceIte, add_zero] using this
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [isSumLengthFeasible_node a b l r α hw, hGb1, hGb2]
        exact ⟨hFl, (isSumLengthFeasible_insert_nil r α Gr).2 hFr, fun _ h => absurd h hnoR⟩
      · exact ⟨false :: pl, mem_leafPositions_node.2 (Or.inl ⟨pl, hpl, rfl⟩), (hcl1 pl).2 hcpl⟩
      · rw [reach_node, ite_eq_left ⟨pl, hpl, (hcl1 pl).2 hcpl⟩, ite_eq_right hnoR, hGb1, hRl]
        ring
      · intro C hC
        obtain ⟨hCl, hCr, hClr⟩ := (isSumLengthFeasible_node a b l r α hw C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have hcC := hcardC C
        rw [hN1]
        split_ifs at hcC with hM
        · by_contra hlt
          have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
          have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
          obtain ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hM
          have h1' := hLl _ hCl hEl ⟨p, hp, (rootConnected_cons.1 hcp).2⟩
          have h2' := hLr _ hCr hEr ⟨q, hq, (rootConnected_cons.1 hcq).2⟩
          have := hClr ⟨p, hp, hcp⟩ ⟨q, hq, hcq⟩
          exact h1 (by linarith)
        · omega
      · intro C hC hNC hconn
        obtain ⟨hCl, hCr, hClr⟩ := (isSumLengthFeasible_node a b l r α hw C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have hcC := hcardC C
        rw [hN1] at hNC
        rw [reach_node]
        split_ifs at hcC with hM
        · obtain ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hM
          rw [ite_eq_left ⟨p, hp, hcp⟩, ite_eq_left ⟨q, hq, hcq⟩]
          by_cases hEl : (clusters l (below false C)).card = (clusters l Gl).card
          · have := hLl _ hCl hEl ⟨p, hp, (rootConnected_cons.1 hcp).2⟩
            have := reach_nonneg hwr (below true C)
            linarith
          · have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
            have := hLr _ hCr hEr ⟨q, hq, (rootConnected_cons.1 hcq).2⟩
            have := reach_nonneg hwl (below false C)
            linarith
        · have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
          have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
          obtain ⟨x, hx, hcx⟩ := hconn
          rcases mem_leafPositions_node.1 hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
          · have hcL : ∃ p ∈ leafPositions l, RootConnected C (false :: p) := ⟨p, hp, hcx⟩
            have hcR : ¬ ∃ q ∈ leafPositions r, RootConnected C (true :: q) := fun h => hM ⟨hcL, h⟩
            rw [ite_eq_left hcL, ite_eq_right hcR]
            have := hLl _ hCl hEl ⟨p, hp, (rootConnected_cons.1 hcx).2⟩
            linarith
          · have hcR : ∃ q ∈ leafPositions r, RootConnected C (true :: q) := ⟨q, hq, hcx⟩
            have hcL : ¬ ∃ p ∈ leafPositions l, RootConnected C (false :: p) := fun h => hM ⟨h, hcR⟩
            rw [ite_eq_right hcL, ite_eq_left hcR]
            have := hLr _ hCr hEr ⟨q, hq, (rootConnected_cons.1 hcx).2⟩
            linarith
    · -- Cut the left edge.
      have hGb1 : below false (insert [false] C0) = insert [] Gl := by
        rw [below_insert]; simp [hbl]
      have hGb2 : below true (insert [false] C0) = Gr := by rw [below_insert]; simp [hbr]
      have hcl1 : ∀ p, ¬ RootConnected (insert [false] C0) (false :: p) := fun p h => by
        rw [rootConnected_cons] at h; exact h.1 (Finset.mem_insert_self _ _)
      have hcr1 : ∀ q, RootConnected (insert [false] C0) (true :: q) ↔ RootConnected Gr q :=
        fun q => by rw [rootConnected_cons, hGb2]; simp [ht0]
      have hnoL : ¬ ∃ p ∈ leafPositions l, RootConnected (insert [false] C0) (false :: p) :=
        fun ⟨p, _, hp⟩ => hcl1 p hp
      have hN1 : (clusters (.node a l b r) (insert [false] C0)).card =
          (clusters l Gl).card + (clusters r Gr).card := by
        have := hcardC (insert [false] C0)
        rw [hGb1, hGb2, clusters_insert_nil] at this
        have hM : ¬ ((∃ p ∈ leafPositions l, RootConnected (insert [false] C0) (false :: p)) ∧
            (∃ q ∈ leafPositions r, RootConnected (insert [false] C0) (true :: q))) :=
          fun ⟨h, _⟩ => hnoL h
        simpa only [hM, ↓reduceIte, add_zero] using this
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [isSumLengthFeasible_node a b l r α hw, hGb1, hGb2]
        exact ⟨(isSumLengthFeasible_insert_nil l α Gl).2 hFl, hFr, fun h _ => absurd h hnoL⟩
      · exact ⟨true :: pr, mem_leafPositions_node.2 (Or.inr ⟨pr, hpr, rfl⟩), (hcr1 pr).2 hcpr⟩
      · rw [reach_node, ite_eq_right hnoL, ite_eq_left ⟨pr, hpr, (hcr1 pr).2 hcpr⟩, hGb2, hRr]
        ring
      · intro C hC
        obtain ⟨hCl, hCr, hClr⟩ := (isSumLengthFeasible_node a b l r α hw C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have hcC := hcardC C
        rw [hN1]
        split_ifs at hcC with hM
        · by_contra hlt
          have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
          have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
          obtain ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hM
          have h1' := hLl _ hCl hEl ⟨p, hp, (rootConnected_cons.1 hcp).2⟩
          have h2' := hLr _ hCr hEr ⟨q, hq, (rootConnected_cons.1 hcq).2⟩
          have := hClr ⟨p, hp, hcp⟩ ⟨q, hq, hcq⟩
          exact h1 (by linarith)
        · omega
      · intro C hC hNC hconn
        obtain ⟨hCl, hCr, hClr⟩ := (isSumLengthFeasible_node a b l r α hw C).1 hC
        have hle1 := hNl _ hCl
        have hle2 := hNr _ hCr
        have hcC := hcardC C
        rw [hN1] at hNC
        rw [reach_node]
        push Not at h2
        split_ifs at hcC with hM
        · obtain ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hM
          rw [ite_eq_left ⟨p, hp, hcp⟩, ite_eq_left ⟨q, hq, hcq⟩]
          by_cases hEr : (clusters r (below true C)).card = (clusters r Gr).card
          · have := hLr _ hCr hEr ⟨q, hq, (rootConnected_cons.1 hcq).2⟩
            have := reach_nonneg hwl (below false C)
            linarith
          · have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
            have := hLl _ hCl hEl ⟨p, hp, (rootConnected_cons.1 hcp).2⟩
            have := reach_nonneg hwr (below true C)
            linarith
        · have hEl : (clusters l (below false C)).card = (clusters l Gl).card := by omega
          have hEr : (clusters r (below true C)).card = (clusters r Gr).card := by omega
          obtain ⟨x, hx, hcx⟩ := hconn
          rcases mem_leafPositions_node.1 hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
          · have hcL : ∃ p ∈ leafPositions l, RootConnected C (false :: p) := ⟨p, hp, hcx⟩
            have hcR : ¬ ∃ q ∈ leafPositions r, RootConnected C (true :: q) := fun h => hM ⟨hcL, h⟩
            rw [ite_eq_left hcL, ite_eq_right hcR]
            have := hLl _ hCl hEl ⟨p, hp, (rootConnected_cons.1 hcx).2⟩
            linarith
          · have hcR : ∃ q ∈ leafPositions r, RootConnected C (true :: q) := ⟨q, hq, hcx⟩
            have hcL : ¬ ∃ p ∈ leafPositions l, RootConnected C (false :: p) := fun h => hM ⟨h, hcR⟩
            rw [ite_eq_right hcL, ite_eq_left hcR]
            have := hLr _ hCr hEr ⟨q, hq, (rootConnected_cons.1 hcx).2⟩
            linarith

/-! ### The greedy cut is optimal -/

/-- **The greedy cut solves the max-diameter problem.** Let $T$ be a rooted binary tree with real
branch lengths of any sign, let $\alpha \ge 0$, and let $C^*$ be the set of edges cut by the greedy
algorithm with $\mathrm{combine} = \max$ (`greedyCut α max T`). Then:

1. every cluster of the clustering defined by $C^*$ has diameter at most $\alpha$;
2. every set $C$ of edges whose clusters all have diameter at most $\alpha$ defines at least as
   many clusters as $C^*$, so $C^*$ solves the max-diameter min-cut partitioning problem on $T$;
3. $C^*$ leaves some leaf connected to the root $o$;
4. among the sets $C$ of item 2 that define as many clusters as $C^*$ and leave some leaf
   connected to $o$, $C^*$ minimizes $B(C, o)$, the largest distance from $o$ to a leaf connected
   to it: for each such $C$, some leaf connected to $o$ in $C$ is at least as far from $o$ as every
   leaf connected to $o$ in $C^*$.

Here the clusters, their diameters and the leaves connected to the root are those of `clusters`,
`IsMaxDiameterFeasible` and `RootConnected`, and distances are `pathLength`. The source's
Theorem 1 speaks of diameters less than $\alpha$; its Definition 1 and Algorithm 1 use diameters
at most $\alpha$, as here. Its $B(C, o)$ is the distance from $o$ to the farthest leaf connected
to $o$, so it is defined when some leaf is connected to $o$.

Source: [M. Balaban, N. Moshiri, U. Mai, X. Jia and S. Mirarab, *TreeCluster: Clustering biological
sequences using phylogenetic trees* (Materials and methods: Definition 1, Algorithm 1 and
Theorem 1)][balaban2019treecluster]. -/
theorem maxDiameter_greedyCut_optimal (T : BranchLengthTree Lf) {α : ℝ} (hα : 0 ≤ α) :
    IsMaxDiameterFeasible T α (greedyCut α max T).1 ∧
    (∀ C, IsMaxDiameterFeasible T α C →
      (clusters T (greedyCut α max T).1).card ≤ (clusters T C).card) ∧
    (∃ p ∈ leafPositions T, RootConnected (greedyCut α max T).1 p) ∧
    (∀ C, IsMaxDiameterFeasible T α C →
      (clusters T C).card = (clusters T (greedyCut α max T).1).card →
      (∃ p ∈ leafPositions T, RootConnected C p) →
      ∃ p ∈ leafPositions T, RootConnected C p ∧
        ∀ q ∈ leafPositions T, RootConnected (greedyCut α max T).1 q →
          pathLength T [] q ≤ pathLength T [] p) := by
  obtain ⟨hF, hB, ⟨p₀, hp₀, hc₀, -⟩, hN, hL⟩ := greedyMax_spec α hα T
  refine ⟨hF, hN, ⟨p₀, hp₀, hc₀⟩, fun C hC hNC hconn => ?_⟩
  obtain ⟨p, hp, hcp, hβ⟩ := hL C hC hNC hconn
  exact ⟨p, hp, hcp, fun q hq hcq => (hB q hq hcq).trans hβ⟩

/-- **The greedy cut solves the sum-length problem.** Let $T$ be a rooted binary tree with
nonnegative branch lengths, let $\alpha \ge 0$, and let $C^*$ be the set of edges cut by the greedy
algorithm with $\mathrm{combine} = +$ (`greedyCut α (· + ·) T`). Then every cluster of the
clustering defined by $C^*$ has total branch length at most $\alpha$, and every set $C$ of edges
whose clusters all have total branch length at most $\alpha$ defines at least as many clusters as
$C^*$: the greedy cut solves the sum-length min-cut partitioning problem on $T$. Here the
clusters and their total branch lengths are those of `clusters`, `spanLength` and
`IsSumLengthFeasible`.

Source: [M. Balaban, N. Moshiri, U. Mai, X. Jia and S. Mirarab, *TreeCluster: Clustering biological
sequences using phylogenetic trees* (Materials and methods: Linear solution for the Sum-length
min-cut partitioning problem)][balaban2019treecluster]. -/
theorem sumLength_greedyCut_optimal (T : BranchLengthTree Lf) {α : ℝ} (hα : 0 ≤ α)
    (hw : ∀ s, 0 ≤ edgeWeight T s) :
    IsSumLengthFeasible T α (greedyCut α (· + ·) T).1 ∧
    ∀ C, IsSumLengthFeasible T α C →
      (clusters T (greedyCut α (· + ·) T).1).card ≤ (clusters T C).card := by
  obtain ⟨hF, -, -, hN, -⟩ := greedySum_spec α hα T hw
  exact ⟨hF, hN⟩

end Cslib.Algorithms.TreeClusterPartitioning
