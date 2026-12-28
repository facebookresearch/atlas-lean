/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Order.Partition.Finpartition
import MathlibExt.Combinatorics.Finpartition.Card

/-!
# Rooted phylogenetic trees and set partitions with blocks of size at least two

A rooted phylogenetic tree on $n$ labelled leaves (internal vertices with at least two children)
is recorded by its clusters, the leaf sets of its vertices: the trees on $\{0, \dots, n - 1\}$
are the hierarchies on that set (`IsHierarchy`), the binary trees are the binary hierarchies
(`IsBinaryHierarchy`), and a forest of such trees whose leaf sets partition $\{0, \dots, n - 1\}$
is a family of nonempty subsets containing every singleton, any two nested or disjoint
(`IsPhylogeneticForest`). Leaves are labelled $0, \dots, n - 1$ rather than $1, \dots, n$, so the
internal labels start at $n$.

The Erdős–Székely and Diaconis–Holmes rule labels the internal vertices one at a time: among the
unlabelled internal vertices whose children are all labelled, the one with the lowest labelled
child gets the next label $n, n + 1, \dots$; the last vertex stays unlabelled. `IsLabellingOrder`
says that a list of the internal vertices is the order this rule produces, phrased through the
greedy order of the children label sets (`IsGreedyOrder`); `labellingOrder` picks it. The
sibling-set partition (`siblingPartition`) has as blocks the children label sets, and for a
forest also the singletons of the labelled roots. The main result,
`siblingPartition_bijOn_setPartitions`, states that this map is a bijection from trees with
$n \ge 2$ leaves onto the partitions of $\{0, \dots, t - 1\}$ into blocks of size at least $2$
with $n = t - \ell(\pi) + 1$, with the counts by numbers of internal vertices, the binary case
(perfect matchings of $\{0, \dots, 2n - 3\}$, counted by $(2n - 3)!!$), and the forest
correspondence with the sets $\Lambda_{[n]}$.

## Main definitions

* `IsPhylogeneticForest`: forests of rooted phylogenetic trees, by their clusters.
* `childClusters`: the children of a vertex.
* `vertexLabel`, `IsGreedyOrder`, `IsLabellingOrder`, `labellingOrder`: the labelling.
* `siblingBlocks`, `siblingPartition`: the sibling-set partition.
* `forestPartition`: the forest–partition correspondence.

## Main results

* `siblingPartition_bijOn_setPartitions`: the labelling is unique and leaves the root of a tree
  unlabelled; the sibling-set map is a bijection from trees on $n \ge 2$ leaves onto the
  partitions with blocks of size at least $2$ and $n = t - \ell(\pi) + 1$, and over all $n$; the
  counts by numbers of internal vertices; the binary case with its count $(2n - 3)!!$; and the
  bijection between forests on $n$ leaves and $\Lambda_{[n]}$, and between all forests and all
  set partitions of the sets $\{0, \dots, t - 1\}$.

## Implementation notes

The inverse map reads a partition $\pi$ of $\{0, \dots, t - 1\}$ with $\ell$ blocks of size at
least $2$ as follows: take its blocks of size at least $2$ in greedy order from $n = t - \ell + 1$
(at step $k$, among the unused blocks whose elements are all less than $n + k$, the one with the
least element; a counting argument shows there is one), make the $k$-th block the children of the
vertex $n + k$, and take as clusters the sets of leaves below the vertices $0, \dots, t$. The
labelling of this forest gives back the greedy order, which makes the two maps inverse.

The source's partition diagrams $\mathcal D^{(\ge 2)}_{[n]}$ are the partitions in
$\Lambda^{(\ge 2)}_{[n]}$ drawn with $n$ upper nodes, so its bijection between trees on $n$ leaves
and these diagrams is the bijection onto the partitions above. The count $(2n - 3)!!$ of binary
hierarchies is `nat_card_binaryHierarchy`, so the binary case also counts the perfect matchings.

The source states its forest correspondence (Theorem 6.5) for partitions of nonempty sets and
sends the trivial forest on $n$ leaves to the all-singleton partition of an $n$-element set,
which satisfies $t - \ell_{\ge 2} + 1 = n + 1$. Here the empty partition is allowed and the
trivial forest is sent to the all-singleton partition of $\{0, \dots, n - 2\}$, which is what
makes the forests on $n$ leaves correspond to $\Lambda_{[n]}$ for every $n \ge 1$.

## References

* [A. Francis and P. D. Jarvis, *Brauer and partition diagram models for phylogenetic trees and
  forests*][francis2022brauer]
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.SiblingPartition

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open scoped Nat

/-! ### Forests as cluster systems -/

section Forest

variable {α : Type*} [DecidableEq α]

/-- **Forests of rooted phylogenetic trees, by their clusters.** A family $H$ of subsets of a
finite set $S$ is a forest on $S$ when its members are nonempty subsets of $S$, every singleton
$\{x\}$ with $x \in S$ belongs to $H$, and any two members are nested or disjoint. It records a
forest of rooted phylogenetic trees (each internal vertex with at least two children) whose leaf
sets partition $S$ by its clusters: a vertex is recorded by the set of leaves below it, the
leaves are the singletons and the roots of the trees are the maximal members. Adding the
condition $S \in H$ gives the hierarchies on $S$, which record single trees.

Source: forests as in [A. Francis and P. D. Jarvis, *Brauer and partition diagram models for
phylogenetic trees and forests* (Section 2, p. 3)][francis2022brauer]; the description by
clusters is derived here. -/
def IsPhylogeneticForest (S : Finset α) (H : Finset (Finset α)) : Prop :=
  (∀ C ∈ H, C.Nonempty ∧ C ⊆ S) ∧ (∀ x ∈ S, {x} ∈ H) ∧
    ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

-- The same children appear elsewhere in the library as Domains'
-- `Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories.children` (the maximal
-- members of `H` strictly inside `C`; equal to `childClusters H C` for all `H` and `C`, but
-- noncomputable and in a library that CSLibExt may not import) and as the predicate
-- `WantedExt.Biology.GreedyPerfectPhylogenyWanted.IsEdge H C D` of CSLibExt's
-- GreedyPerfectPhylogeny, which also asks `C ∈ H` and, for a member `C` of a forest `H`, holds
-- exactly when `D ∈ childClusters H C`. This finset form computes, as the tests need.
/-- **Children of a vertex in a cluster system.** For a family $H$ of finite sets and a set $C$,
the children of $C$ are the members $D \in H$ with $D \subsetneq C$ such that no member
$E \in H$ satisfies $D \subsetneq E \subsetneq C$. In a forest these are the vertices whose parent
is the vertex with cluster $C$.

Source: children as in [A. Francis and P. D. Jarvis, *Brauer and partition diagram models for
phylogenetic trees and forests* (Section 2, p. 2)][francis2022brauer]; the description by
clusters is derived here. -/
def childClusters (H : Finset (Finset α)) (C : Finset α) : Finset (Finset α) :=
  H.filter fun D => D ⊂ C ∧ ∀ E ∈ H, D ⊂ E → ¬E ⊂ C

variable {S : Finset α} {H : Finset (Finset α)}

private theorem mem_childClusters {C D : Finset α} :
    D ∈ childClusters H C ↔ D ∈ H ∧ D ⊂ C ∧ ∀ E ∈ H, D ⊂ E → ¬E ⊂ C := by
  simp [childClusters]

omit [DecidableEq α] in
private theorem IsPhylogeneticForest.nested (hF : IsPhylogeneticForest S H) {C D : Finset α}
    (hC : C ∈ H) (hD : D ∈ H) {x : α} (hxC : x ∈ C) (hxD : x ∈ D) : C ⊆ D ∨ D ⊆ C := by
  rcases hF.2.2 C hC D hD with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hxD (Finset.disjoint_left.mp h hxC)

private theorem exists_child_superset {C D : Finset α} (hD : D ∈ H) (hDC : D ⊂ C) :
    ∃ E ∈ childClusters H C, D ⊆ E := by
  obtain ⟨E, hE, hmax⟩ := Finset.exists_max_image (H.filter fun E => D ⊆ E ∧ E ⊂ C) Finset.card
    ⟨D, Finset.mem_filter.mpr ⟨hD, le_rfl, hDC⟩⟩
  rw [Finset.mem_filter] at hE
  refine ⟨E, mem_childClusters.mpr ⟨hE.1, hE.2.2, fun E' hE' hEE' hE'C => ?_⟩, hE.2.1⟩
  have := hmax E' (Finset.mem_filter.mpr ⟨hE', hE.2.1.trans hEE'.subset, hE'C⟩)
  exact absurd (Finset.card_lt_card hEE') (not_lt.mpr this)

private theorem IsPhylogeneticForest.exists_child_mem (hF : IsPhylogeneticForest S H)
    {C : Finset α} (hC : C ∈ H) (hcard : 1 < C.card) {x : α} (hx : x ∈ C) :
    ∃ E ∈ childClusters H C, x ∈ E := by
  have hxS : x ∈ S := (hF.1 C hC).2 hx
  have hsub : {x} ⊂ C := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
    rintro rfl
    simp at hcard
  obtain ⟨E, hE, hxE⟩ := exists_child_superset (hF.2.1 x hxS) hsub
  exact ⟨E, hE, Finset.singleton_subset_iff.mp hxE⟩

private theorem IsPhylogeneticForest.disjoint_of_mem_childClusters
    (hF : IsPhylogeneticForest S H) {C D₁ D₂ : Finset α} (h₁ : D₁ ∈ childClusters H C)
    (h₂ : D₂ ∈ childClusters H C) (hne : D₁ ≠ D₂) : Disjoint D₁ D₂ := by
  rw [mem_childClusters] at h₁ h₂
  rcases hF.2.2 D₁ h₁.1 D₂ h₂.1 with h | h | h
  · exact absurd h₂.2.1 (h₁.2.2 D₂ h₂.1 (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩))
  · exact absurd h₁.2.1 (h₂.2.2 D₁ h₁.1 (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne.symm⟩))
  · exact h

private theorem IsPhylogeneticForest.biUnion_childClusters (hF : IsPhylogeneticForest S H)
    {C : Finset α} (hC : C ∈ H) (hcard : 1 < C.card) :
    (childClusters H C).biUnion id = C := by
  ext x
  simp only [Finset.mem_biUnion, id]
  constructor
  · rintro ⟨E, hE, hxE⟩
    exact (mem_childClusters.mp hE).2.1.subset hxE
  · intro hx
    exact hF.exists_child_mem hC hcard hx

private theorem IsPhylogeneticForest.two_le_card_childClusters (hF : IsPhylogeneticForest S H)
    {C : Finset α} (hC : C ∈ H) (hcard : 1 < C.card) : 2 ≤ (childClusters H C).card := by
  obtain ⟨x, hx⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨E, hE, -⟩ := hF.exists_child_mem hC hcard hx
  by_contra hlt
  have h1 : (childClusters H C).card = 1 := by
    have := Finset.card_pos.mpr ⟨E, hE⟩
    omega
  obtain ⟨E', hE'⟩ := Finset.card_eq_one.mp h1
  have hmem : E' ∈ childClusters H C := by
    rw [hE']
    exact Finset.mem_singleton_self _
  have hEq : E' = C := by simpa [hE'] using hF.biUnion_childClusters hC hcard
  exact (mem_childClusters.mp hmem).2.1.ne hEq

private theorem IsPhylogeneticForest.parent_unique (hF : IsPhylogeneticForest S H)
    {C₁ C₂ D : Finset α} (hC₁ : C₁ ∈ H) (hC₂ : C₂ ∈ H)
    (h₁ : D ∈ childClusters H C₁) (h₂ : D ∈ childClusters H C₂) : C₁ = C₂ := by
  rw [mem_childClusters] at h₁ h₂
  obtain ⟨x, hx⟩ := (hF.1 D h₁.1).1
  rcases hF.nested hC₁ hC₂ (h₁.2.1.subset hx) (h₂.2.1.subset hx) with h | h
  · by_contra hne
    exact h₂.2.2 C₁ hC₁ h₁.2.1 (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)
  · by_contra hne
    exact h₁.2.2 C₂ hC₂ h₂.2.1 (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm hne⟩)

omit [DecidableEq α] in
private theorem IsPhylogeneticForest.eq_singleton_of_card_le_one (hF : IsPhylogeneticForest S H)
    {D : Finset α} (hD : D ∈ H) (hcard : D.card ≤ 1) : ∃ x ∈ S, D = {x} := by
  obtain ⟨x, hx⟩ := (hF.1 D hD).1
  refine ⟨x, (hF.1 D hD).2 hx, ?_⟩
  exact (Finset.card_le_one.mp hcard |> fun h => Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hx, fun y hy => h y hy x hx⟩)

end Forest

/-! ### Labels and greedy orders -/

/-- **Vertex labels from a labelling order.** Given $n$ and a list $o$ of finite sets of natural
numbers, a set $C$ that occurs in $o$ at position $k$ (counting from $0$, first occurrence) gets
the label $n + k$; any other set gets the largest of its elements ($0$ for the empty set), so a
leaf $\{i\}$ gets the label $i$.

Source: derived here. -/
def vertexLabel (n : ℕ) (ord : List (Finset ℕ)) (C : Finset ℕ) : ℕ :=
  if C ∈ ord then n + ord.idxOf C else C.sup id

/-- **Greedy order of blocks.** A list $L = (B_0, \dots, B_{\ell-1})$ of finite sets of natural
numbers is in greedy order from $n$ when, for every position $k < \ell$, every element of $B_k$ is
less than $n + k$, and every later block $B_j$ ($j > k$) whose elements are all less than $n + k$
has a strictly larger least element than $B_k$, where the least element of the empty set counts
as larger than every natural number. Reading the numbers less than $n + k$ as the labels given
before step $k$, the block $B_k$ is, among the blocks not used before step $k$ whose elements are
all labelled, the one with the lowest label.

Source: introduced here for any list of finite sets of natural numbers; for the blocks with at
least two elements of a set partition, it is the order in which [A. Francis and P. D. Jarvis,
*Brauer and partition diagram models for phylogenetic trees and forests* (proof of Theorem 6.5,
pp. 18–19, and Algorithm 2, p. 20)][francis2022brauer] give the blocks a new parent vertex each,
with labels starting from $1$ there. -/
def IsGreedyOrder (n : ℕ) (L : List (Finset ℕ)) : Prop :=
  ∀ (k : ℕ) (hk : k < L.length), L[k] ⊆ Finset.range (n + k) ∧
    ∀ (j : ℕ) (hj : j < L.length), k < j → L[j] ⊆ Finset.range (n + k) → L[k].min < L[j].min

/-- **The Erdős–Székely and Diaconis–Holmes labelling order.** Let $H$ be a family of finite sets
of natural numbers (the clusters of a forest on $\{0, \dots, n - 1\}$). A list $o$ is a labelling
order of $H$ when it lists every member of $H$ with at least two elements (the internal vertices)
exactly once and nothing else, and the sets of children labels, taken along $o$, are in greedy
order from $n$: the $k$-th internal vertex of $o$ gets the label $n + k$, a leaf $\{i\}$ keeps
the label $i$ (and the empty set, if it is a member, gets the label $0$), and for every $k$ the
$k$-th vertex has all its children labelled below $n + k$ and, among the vertices after it in $o$
whose children are all labelled below $n + k$, it has the child with the lowest label. This is
the labelling that, one vertex at a time, picks among the unlabelled internal vertices whose
children are all labelled the one with the lowest labelled child and gives it the next label
$n, n + 1, \dots$; the last vertex of $o$ is the one the procedure leaves unlabelled. The labels
here start from $0$: leaves $0, \dots, n - 1$ and internal vertices $n, n + 1, \dots$ stand for
the leaves $1, \dots, n$ and the labels $n + 1, n + 2, \dots$ of the usual description.

Source: [A. Francis and P. D. Jarvis, *Brauer and partition diagram models for phylogenetic
trees and forests* (Algorithm 1, p. 3; Section 6.1, p. 14; proof of Theorem 6.5,
p. 18)][francis2022brauer]. -/
def IsLabellingOrder (n : ℕ) (H : Finset (Finset ℕ)) (ord : List (Finset ℕ)) : Prop :=
  ord.Nodup ∧ (∀ C, C ∈ ord ↔ C ∈ H ∧ 1 < C.card) ∧
    IsGreedyOrder n (ord.map fun C => (childClusters H C).image (vertexLabel n ord))

/-- The label `labelWith base n ord C`: position-based for members of `ord`, `base` otherwise. -/
private def labelWith (base : Finset ℕ → ℕ) (n : ℕ) (ord : List (Finset ℕ)) (C : Finset ℕ) :
    ℕ :=
  if C ∈ ord then n + ord.idxOf C else base C

private theorem vertexLabel_eq_labelWith (n : ℕ) (ord : List (Finset ℕ)) :
    vertexLabel n ord = labelWith (fun C => C.sup id) n ord := rfl

private theorem labelWith_cons (base : Finset ℕ → ℕ) (n : ℕ) {C₀ : Finset ℕ}
    {ord : List (Finset ℕ)} (h : C₀ ∉ ord) :
    labelWith base n (C₀ :: ord) = labelWith (Function.update base C₀ n) (n + 1) ord := by
  funext D
  by_cases hD : D = C₀
  · subst hD
    simp [labelWith, h]
  · by_cases hDo : D ∈ ord
    · simp only [labelWith, List.mem_cons, hD, hDo, or_true, ite_true]
      rw [List.idxOf_cons_ne _ (Ne.symm hD)]
      omega
    · simp [labelWith, hD, hDo]

private theorem isGreedyOrder_cons {n : ℕ} {B : Finset ℕ} {L : List (Finset ℕ)} :
    IsGreedyOrder n (B :: L) ↔
      (B ⊆ Finset.range n ∧ ∀ B' ∈ L, B' ⊆ Finset.range n → B.min < B'.min) ∧
        IsGreedyOrder (n + 1) L := by
  constructor
  · intro h
    refine ⟨⟨(h 0 (by simp)).1, fun B' hB' hsub => ?_⟩, fun k hk => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB'
      have := (h 0 (by simp)).2 (j + 1) (by simp; omega) (by omega) (by simpa using hsub)
      simpa using this
    · have h' := h (k + 1) (by simp; omega)
      have hk' : n + (k + 1) = n + 1 + k := by omega
      refine ⟨by simpa [hk'] using h'.1, fun j hj hkj hsub => ?_⟩
      have := h'.2 (j + 1) (by simp; omega) (by omega) (by simpa [hk'] using hsub)
      simpa using this
  · rintro ⟨⟨hB, hmin⟩, hL⟩ k hk
    cases k with
    | zero =>
      refine ⟨by simpa using hB, fun j hj h0j hsub => ?_⟩
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hsub ⊢
        exact hmin _ (List.getElem_mem _) (by simpa using hsub)
    | succ k =>
      have hk' : n + (k + 1) = n + 1 + k := by omega
      obtain ⟨h1, h2⟩ := hL k (by simp at hk; omega)
      refine ⟨by simpa [hk'] using h1, fun j hj hkj hsub => ?_⟩
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getElem_cons_succ] at hsub ⊢
        exact h2 j (by simp at hj; omega) (by omega) (by simpa [hk'] using hsub)

private theorem IsGreedyOrder.eq_of_mem_iff {n : ℕ} {L L' : List (Finset ℕ)}
    (h : IsGreedyOrder n L) (h' : IsGreedyOrder n L') (hn : L.Nodup) (hn' : L'.Nodup)
    (hmem : ∀ B, B ∈ L ↔ B ∈ L') : L = L' := by
  induction L generalizing n L' with
  | nil =>
    cases L' with
    | nil => rfl
    | cons B' L' => simpa using (hmem B').mpr (by simp)
  | cons B L ih =>
    cases L' with
    | nil => simpa using (hmem B).mp (by simp)
    | cons B' L' =>
      rw [isGreedyOrder_cons] at h h'
      have hBB' : B = B' := by
        by_contra hne
        have hB'L : B' ∈ L := by
          rcases List.mem_cons.mp ((hmem B').mpr (by simp)) with h | h
          · exact absurd h.symm hne
          · exact h
        have hBL' : B ∈ L' := by
          rcases List.mem_cons.mp ((hmem B).mp (by simp)) with h | h
          · exact absurd h hne
          · exact h
        exact absurd ((h.1.2 B' hB'L h'.1.1).trans (h'.1.2 B hBL' h.1.1)) (lt_irrefl _)
      subst hBB'
      have hBL := (List.nodup_cons.mp hn).1
      have hBL' := (List.nodup_cons.mp hn').1
      congr 1
      refine ih h.2 h'.2 (List.nodup_cons.mp hn).2 (List.nodup_cons.mp hn').2 fun C => ?_
      constructor
      · intro hC
        rcases List.mem_cons.mp ((hmem C).mp (List.mem_cons_of_mem _ hC)) with h | h
        · subst h
          exact absurd hC hBL
        · exact h
      · intro hC
        rcases List.mem_cons.mp ((hmem C).mpr (List.mem_cons_of_mem _ hC)) with h | h
        · subst h
          exact absurd hC hBL'
        · exact h

private theorem min_ne_of_disjoint {B B' : Finset ℕ} (hB : B.Nonempty) (hd : Disjoint B B') :
    B.min ≠ B'.min := by
  intro heq
  obtain ⟨a, ha⟩ := Finset.min_of_nonempty hB
  exact Finset.disjoint_left.mp hd (Finset.mem_of_min ha) (Finset.mem_of_min (heq ▸ ha))

private theorem exists_isGreedyOrder_aux (m : ℕ) :
    ∀ (n : ℕ) (P : Finset (Finset ℕ)), P.card = m → (∀ B ∈ P, B.Nonempty) →
      (P : Set (Finset ℕ)).PairwiseDisjoint id → (∀ B ∈ P, B ⊆ Finset.range (n + m - 1)) →
      ∃ L : List (Finset ℕ), L.Nodup ∧ (∀ B, B ∈ L ↔ B ∈ P) ∧ IsGreedyOrder n L := by
  induction m with
  | zero =>
    intro n P hP _ _ _
    refine ⟨[], List.nodup_nil, by simp [Finset.card_eq_zero.mp hP], fun k hk => ?_⟩
    simp at hk
  | succ m ih =>
    intro n P hP hne hdisj hsub
    have havail : (P.filter (· ⊆ Finset.range n)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      have hex : ∀ B ∈ P, ∃ x ∈ B, n ≤ x := fun B hB => by
        by_contra hall
        simp only [not_exists, not_and, not_le] at hall
        exact hempty hB fun x hx => Finset.mem_range.mpr (hall x hx)
      choose f hf using hex
      let g : Finset ℕ → ℕ := fun B => if hB : B ∈ P then f B hB else 0
      have hmaps : ∀ B ∈ P, g B ∈ Finset.Ico n (n + m) := fun B hB => by
        simp only [g, hB, dite_true, Finset.mem_Ico]
        refine ⟨(hf B hB).2, ?_⟩
        have := Finset.mem_range.mp (hsub B hB (hf B hB).1)
        omega
      have hinj : Set.InjOn g P := fun B hB B' hB' hgg => by
        by_contra hne'
        have hd := hdisj hB hB' hne'
        simp only [g, Finset.mem_coe.mp hB, Finset.mem_coe.mp hB', dite_true] at hgg
        have h1 := (hf B hB).1
        have h2 := (hf B' hB').1
        rw [hgg] at h1
        exact Finset.disjoint_left.mp hd h1 h2
      have := Finset.card_le_card_of_injOn g hmaps hinj
      simp at this
      omega
    obtain ⟨B₀, hB₀, hmin⟩ := Finset.exists_min_image _ Finset.min havail
    rw [Finset.mem_filter] at hB₀
    have hP' : (P.erase B₀).card = m := by rw [Finset.card_erase_of_mem hB₀.1, hP]; rfl
    obtain ⟨L', hnd, hmem, hgr⟩ := ih (n + 1) (P.erase B₀) hP'
      (fun B hB => hne B (Finset.mem_of_mem_erase hB))
      (hdisj.subset (by simp [Finset.coe_erase]))
      (fun B hB => by
        have := hsub B (Finset.mem_of_mem_erase hB)
        rwa [show n + (m + 1) - 1 = n + 1 + m - 1 by omega] at this)
    refine ⟨B₀ :: L', List.nodup_cons.mpr ⟨fun h => by simpa using (hmem B₀).mp h, hnd⟩,
      fun B => ?_, isGreedyOrder_cons.mpr ⟨⟨hB₀.2, fun B' hB' hsub' => ?_⟩, hgr⟩⟩
    · rw [List.mem_cons, hmem, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨-, h⟩)
        · exact hB₀.1
        · exact h
      · intro hB
        by_cases h : B = B₀
        · exact Or.inl h
        · exact Or.inr ⟨h, hB⟩
    · have hB'P := (hmem B').mp hB'
      rw [Finset.mem_erase] at hB'P
      refine lt_of_le_of_ne (hmin B' (Finset.mem_filter.mpr ⟨hB'P.2, hsub'⟩)) ?_
      exact min_ne_of_disjoint (hne B₀ hB₀.1) (hdisj hB₀.1 hB'P.2 (Ne.symm hB'P.1))

/-! ### Existence and uniqueness of the labelling order -/

/-- A labelling order of the clusters `R`, with base labels `base` and first new label `n`. -/
private def IsLabellingWith (base : Finset ℕ → ℕ) (n : ℕ) (H R : Finset (Finset ℕ))
    (ord : List (Finset ℕ)) : Prop :=
  ord.Nodup ∧ (∀ C, C ∈ ord ↔ C ∈ R) ∧
    IsGreedyOrder n (ord.map fun C => (childClusters H C).image (labelWith base n ord))

private theorem isLabellingOrder_iff {n : ℕ} {H : Finset (Finset ℕ)} {ord : List (Finset ℕ)} :
    IsLabellingOrder n H ord ↔
      IsLabellingWith (fun C => C.sup id) n H (H.filter fun C => 1 < C.card) ord := by
  simp only [IsLabellingOrder, IsLabellingWith, vertexLabel_eq_labelWith, Finset.mem_filter]

private theorem labelWith_lt_iff {base : Finset ℕ → ℕ} {n m : ℕ} {ord : List (Finset ℕ)}
    {D : Finset ℕ} (hm : m ≤ n) : labelWith base n ord D < m ↔ D ∉ ord ∧ base D < m := by
  unfold labelWith
  split_ifs with h
  · simp only [h, not_true_eq_false, false_and, iff_false, not_lt]
    omega
  · simp [h]

private theorem image_labelWith_eq {base : Finset ℕ → ℕ} {n : ℕ} {ord ord' : List (Finset ℕ)}
    (hmem : ∀ C, C ∈ ord ↔ C ∈ ord') {X : Finset (Finset ℕ)}
    (hX : X.image (labelWith base n ord) ⊆ Finset.range n) :
    X.image (labelWith base n ord') = X.image (labelWith base n ord) := by
  apply Finset.image_congr
  intro D hD
  have := (labelWith_lt_iff le_rfl).mp (Finset.mem_range.mp (hX (Finset.mem_image_of_mem _ hD)))
  have h' : D ∉ ord' := fun h => this.1 ((hmem D).mpr h)
  simp [labelWith, this.1, h']

private theorem IsLabellingWith.eq {base : Finset ℕ → ℕ} {n : ℕ} {H R : Finset (Finset ℕ)}
    {ord ord' : List (Finset ℕ)} (h : IsLabellingWith base n H R ord)
    (h' : IsLabellingWith base n H R ord') : ord = ord' := by
  induction ord generalizing base n R ord' with
  | nil =>
    cases ord' with
    | nil => rfl
    | cons C' o' => simpa using (h.2.1 C').mpr ((h'.2.1 C').mp (by simp))
  | cons C o ih =>
    cases ord' with
    | nil => simpa using (h'.2.1 C).mpr ((h.2.1 C).mp (by simp))
    | cons C' o' =>
      obtain ⟨hnd, hmem, hgr⟩ := h
      obtain ⟨hnd', hmem', hgr'⟩ := h'
      have hCo := (List.nodup_cons.mp hnd).1
      have hiff : ∀ E, E ∈ C :: o ↔ E ∈ C' :: o' := fun E => (hmem E).trans (hmem' E).symm
      rw [List.map_cons, isGreedyOrder_cons] at hgr hgr'
      have hCC' : C = C' := by
        by_contra hne
        have hCo' : C ∈ o' := by
          rcases List.mem_cons.mp ((hiff C).mp (by simp)) with h | h
          · exact absurd h hne
          · exact h
        have hC'o : C' ∈ o := by
          rcases List.mem_cons.mp ((hiff C').mpr (by simp)) with h | h
          · exact absurd h.symm hne
          · exact h
        have e1 := image_labelWith_eq hiff hgr.1.1
        have e2 := image_labelWith_eq (fun E => (hiff E).symm) hgr'.1.1
        have l1 := hgr'.1.2 _ (List.mem_map_of_mem hCo') (e1 ▸ hgr.1.1)
        have l2 := hgr.1.2 _ (List.mem_map_of_mem hC'o) (e2 ▸ hgr'.1.1)
        rw [e1] at l1
        rw [e2] at l2
        exact absurd (l1.trans l2) (lt_irrefl _)
      subst hCC'
      rw [labelWith_cons base n hCo] at hgr
      rw [labelWith_cons base n (List.nodup_cons.mp hnd').1] at hgr'
      congr 1
      refine ih (R := R.erase C) ⟨(List.nodup_cons.mp hnd).2, fun E => ?_, hgr.2⟩
        ⟨(List.nodup_cons.mp hnd').2, fun E => ?_, hgr'.2⟩
      · rw [Finset.mem_erase, ← hmem, List.mem_cons]
        constructor
        · intro hE
          exact ⟨fun h => hCo (h ▸ hE), Or.inr hE⟩
        · rintro ⟨hne, h | h⟩
          · exact absurd h hne
          · exact h
      · rw [Finset.mem_erase, ← hmem', List.mem_cons]
        constructor
        · intro hE
          exact ⟨fun h => (List.nodup_cons.mp hnd').1 (h ▸ hE), Or.inr hE⟩
        · rintro ⟨hne, h | h⟩
          · exact absurd h hne
          · exact h

private theorem exists_isLabellingWith_aux {S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hF : IsPhylogeneticForest S H) (m : ℕ) :
    ∀ (base : Finset ℕ → ℕ) (n : ℕ) (R : Finset (Finset ℕ)), R.card = m →
      (∀ C ∈ R, C ∈ H ∧ 1 < C.card) → (∀ D ∈ H, D ∉ R → base D < n) →
      Set.InjOn base {D | D ∈ H ∧ D ∉ R} → ∃ ord, IsLabellingWith base n H R ord := by
  induction m with
  | zero =>
    intro base n R hR _ _ _
    refine ⟨[], List.nodup_nil, by simp [Finset.card_eq_zero.mp hR], fun k hk => ?_⟩
    simp at hk
  | succ m ih =>
    intro base n R hR hRH hlt hinj
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    set A := R.filter fun C => ∀ D ∈ childClusters H C, D ∉ R with hA
    have hAne : A.Nonempty := by
      obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image R Finset.card hRne
      refine ⟨C, Finset.mem_filter.mpr ⟨hC, fun D hD hDR => ?_⟩⟩
      have := hmin D hDR
      exact absurd (Finset.card_lt_card (mem_childClusters.mp hD).2.1) (not_lt.mpr this)
    obtain ⟨C₀, hC₀A, hmin⟩ := Finset.exists_min_image A
      (fun C => ((childClusters H C).image base).min) hAne
    obtain ⟨hC₀R, hC₀ch⟩ := Finset.mem_filter.mp hC₀A
    set base' := Function.update base C₀ n with hbase'
    have hR' : (R.erase C₀).card = m := by rw [Finset.card_erase_of_mem hC₀R, hR]; rfl
    obtain ⟨ord', hnd', hmem', hgr'⟩ := ih base' (n + 1) (R.erase C₀) hR'
      (fun C hC => hRH C (Finset.mem_of_mem_erase hC))
      (fun D hD hDR => by
        by_cases hDC : D = C₀
        · subst hDC
          simp [hbase']
        · have h1 : D ∉ R := fun h => hDR (Finset.mem_erase.mpr ⟨hDC, h⟩)
          have := hlt D hD h1
          simp only [hbase', Function.update_of_ne hDC]
          omega)
      (fun D hD D' hD' heq => by
        obtain ⟨hDH, hDR⟩ := hD
        obtain ⟨hD'H, hD'R⟩ := hD'
        by_cases hDC : D = C₀ <;> by_cases hD'C : D' = C₀
        · rw [hDC, hD'C]
        · exfalso
          have h1 : D' ∉ R := fun h => hD'R (Finset.mem_erase.mpr ⟨hD'C, h⟩)
          have := hlt D' hD'H h1
          simp only [hbase', hDC, Function.update_self, Function.update_of_ne hD'C] at heq
          omega
        · exfalso
          have h1 : D ∉ R := fun h => hDR (Finset.mem_erase.mpr ⟨hDC, h⟩)
          have := hlt D hDH h1
          simp only [hbase', hD'C, Function.update_self, Function.update_of_ne hDC] at heq
          omega
        · have h1 : D ∉ R := fun h => hDR (Finset.mem_erase.mpr ⟨hDC, h⟩)
          have h2 : D' ∉ R := fun h => hD'R (Finset.mem_erase.mpr ⟨hD'C, h⟩)
          simp only [hbase', Function.update_of_ne hDC, Function.update_of_ne hD'C] at heq
          exact hinj ⟨hDH, h1⟩ ⟨hD'H, h2⟩ heq)
    have hC₀o : C₀ ∉ ord' := fun h => by simpa using (hmem' C₀).mp h
    -- labels of children of an available cluster are their base labels
    have hchild : ∀ C, (∀ D ∈ childClusters H C, D ∉ R) →
        (childClusters H C).image (labelWith base' (n + 1) ord') =
          (childClusters H C).image base := by
      intro C hC
      apply Finset.image_congr
      intro D hD
      have hDR := hC D hD
      have hDo : D ∉ ord' := fun h => hDR (Finset.mem_of_mem_erase ((hmem' D).mp h))
      have hDC : D ≠ C₀ := fun h => hDR (h ▸ hC₀R)
      simp [labelWith, hDo, hbase', Function.update_of_ne hDC]
    refine ⟨C₀ :: ord', List.nodup_cons.mpr ⟨hC₀o, hnd'⟩, fun E => ?_, ?_⟩
    · rw [List.mem_cons, hmem', Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨-, h⟩)
        · exact hC₀R
        · exact h
      · intro hE
        by_cases h : E = C₀
        · exact Or.inl h
        · exact Or.inr ⟨h, hE⟩
    rw [List.map_cons, labelWith_cons base n hC₀o, isGreedyOrder_cons]
    refine ⟨⟨?_, ?_⟩, hgr'⟩
    · rw [hchild C₀ hC₀ch]
      intro x hx
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (hlt D (mem_childClusters.mp hD).1 (hC₀ch D hD))
    · intro B' hB' hsub
      obtain ⟨C, hCo, rfl⟩ := List.mem_map.mp hB'
      have hCR := Finset.mem_erase.mp ((hmem' C).mp hCo)
      have hCavail : ∀ D ∈ childClusters H C, D ∉ R := by
        intro D hD hDR
        have hlab := Finset.mem_range.mp (hsub (Finset.mem_image_of_mem _ hD))
        rw [labelWith_lt_iff (by omega)] at hlab
        have hDC : D ≠ C₀ := by
          rintro rfl
          simp at hlab
        exact hlab.1 ((hmem' D).mpr (Finset.mem_erase.mpr ⟨hDC, hDR⟩))
      rw [hchild C₀ hC₀ch, hchild C hCavail]
      refine lt_of_le_of_ne (hmin C (Finset.mem_filter.mpr ⟨hCR.2, hCavail⟩)) ?_
      obtain ⟨D₀, hD₀⟩ : (childClusters H C₀).Nonempty := Finset.card_pos.mp (by
        have := hF.two_le_card_childClusters (hRH C₀ hC₀R).1 (hRH C₀ hC₀R).2
        omega)
      refine min_ne_of_disjoint ⟨_, Finset.mem_image_of_mem _ hD₀⟩ ?_
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨D₂, hD₂, heq⟩ := Finset.mem_image.mp hx₂
      have hD₁₂ : D₂ = D₁ := hinj ⟨(mem_childClusters.mp hD₂).1, hCavail D₂ hD₂⟩
        ⟨(mem_childClusters.mp hD₁).1, hC₀ch D₁ hD₁⟩ heq
      subst hD₁₂
      exact hCR.1 (hF.parent_unique (hRH C hCR.2).1 (hRH C₀ hC₀R).1 hD₂ hD₁)

/-- Every forest has a labelling order. -/
private theorem exists_isLabellingOrder {n : ℕ} {H : Finset (Finset ℕ)}
    (hF : IsPhylogeneticForest (Finset.range n) H) : ∃ ord, IsLabellingOrder n H ord := by
  simp only [isLabellingOrder_iff]
  refine exists_isLabellingWith_aux hF _ _ n _ rfl (fun C hC => Finset.mem_filter.mp hC)
    (fun D hD hDR => ?_) (fun D hD D' hD' heq => ?_)
  · have hcard : D.card ≤ 1 := by
      by_contra h
      exact hDR (Finset.mem_filter.mpr ⟨hD, by omega⟩)
    obtain ⟨x, hx, rfl⟩ := hF.eq_singleton_of_card_le_one hD hcard
    simpa using hx
  · have h1 : D.card ≤ 1 := by
      by_contra h
      exact hD.2 (Finset.mem_filter.mpr ⟨hD.1, by omega⟩)
    have h2 : D'.card ≤ 1 := by
      by_contra h
      exact hD'.2 (Finset.mem_filter.mpr ⟨hD'.1, by omega⟩)
    obtain ⟨x, -, rfl⟩ := hF.eq_singleton_of_card_le_one hD.1 h1
    obtain ⟨y, -, rfl⟩ := hF.eq_singleton_of_card_le_one hD'.1 h2
    simp only [Finset.sup_singleton, id] at heq
    rw [heq]

/-- The labelling order is unique. -/
private theorem IsLabellingOrder.eq {n : ℕ} {H : Finset (Finset ℕ)} {ord ord' : List (Finset ℕ)}
    (h : IsLabellingOrder n H ord) (h' : IsLabellingOrder n H ord') : ord = ord' :=
  (isLabellingOrder_iff.mp h).eq (isLabellingOrder_iff.mp h')

/-- **The labelling order of a forest.** For a natural number $n$ and a family $H$ of finite sets
of natural numbers, a labelling order of $H$ when $H$ has one, chosen among them, and the empty
list otherwise. A labelling order of $H$ lists the members of $H$ with at least two elements (the
internal vertices) exactly once each, in the order of the Erdős–Székely and Diaconis–Holmes
labelling from $n$: the $k$-th vertex of the list gets the label $n + k$ (counting from $0$), a
leaf $\{i\}$ keeps the label $i$ (and the empty set, if it is a member, gets the label $0$), and
each vertex has all its children labelled before its turn and, among the vertices after it in
the list whose children are labelled by then, the child with the lowest label.

Source: [A. Francis and P. D. Jarvis, *Brauer and partition diagram models for phylogenetic
trees and forests* (Algorithm 1, p. 3; Section 6.1, p. 14; proof of Theorem 6.5,
p. 18)][francis2022brauer]. -/
noncomputable def labellingOrder (n : ℕ) (H : Finset (Finset ℕ)) : List (Finset ℕ) :=
  open Classical in if h : ∃ ord, IsLabellingOrder n H ord then h.choose else []

private theorem labellingOrder_eq {n : ℕ} {H : Finset (Finset ℕ)} {ord : List (Finset ℕ)}
    (h : IsLabellingOrder n H ord) : labellingOrder n H = ord := by
  unfold labellingOrder
  split_ifs with hex
  · exact hex.choose_spec.eq h
  · exact absurd ⟨ord, h⟩ hex

private theorem isLabellingOrder_labellingOrder {n : ℕ} {H : Finset (Finset ℕ)}
    (hF : IsPhylogeneticForest (Finset.range n) H) :
    IsLabellingOrder n H (labellingOrder n H) := by
  obtain ⟨ord, h⟩ := exists_isLabellingOrder hF
  rw [labellingOrder_eq h]
  exact h

/-- **Sibling sets of a labelled forest.** For a natural number $n$, a family $H$ of finite sets
of natural numbers and a list $o$ (its labelling order), label a set occurring in $o$ at position
$k$ (counting from $0$, first occurrence) by $n + k$ and any other set by its largest element (so
a leaf $\{i\}$ has label $i$). The blocks are: for each set $C$ in $o$, the set of labels of the
children of $C$ in $H$; and for each maximal member $R$ of $H$ (a root) other than the last set
of $o$, the singleton of the label of $R$.

Source: [A. Francis and P. D. Jarvis, *Brauer and partition diagram models for phylogenetic
trees and forests* (Section 6.1, p. 14, and proof of Theorem 6.5, p. 18)][francis2022brauer]. -/
def siblingBlocks (n : ℕ) (H : Finset (Finset ℕ)) (ord : List (Finset ℕ)) :
    Finset (Finset ℕ) :=
  ord.toFinset.image (fun C => (childClusters H C).image (vertexLabel n ord)) ∪
    (H.filter fun R => (∀ E ∈ H, ¬R ⊂ E) ∧ ord.getLast? ≠ some R).image
      fun R => {vertexLabel n ord R}

/-! ### The forest of a list of blocks -/

/-- `IsChild n L y x`: `x = n + k` and `y` lies in the block `L[k]`. -/
private def IsChild (n : ℕ) (L : List (Finset ℕ)) (y x : ℕ) : Prop :=
  ∃ k, ∃ hk : k < L.length, x = n + k ∧ y ∈ L[k]

open Classical in
/-- The leaves `i < n` below the vertex `x`. -/
private noncomputable def cl (n : ℕ) (L : List (Finset ℕ)) (x : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => Relation.ReflTransGen (IsChild n L) i x

/-- The clusters of the vertices `0, …, n + |L| - 1`. -/
private noncomputable def recon (n : ℕ) (L : List (Finset ℕ)) : Finset (Finset ℕ) :=
  (Finset.range (n + L.length)).image (cl n L)

/-- The blocks of a forest built from a list: each block's labels come before its parent's, the
blocks are pairwise disjoint, and each has at least two elements. -/
private structure ValidBlocks (n : ℕ) (L : List (Finset ℕ)) : Prop where
  sub : ∀ (k : ℕ) (hk : k < L.length), L[k] ⊆ Finset.range (n + k)
  disj : ∀ (j k : ℕ) (hj : j < L.length) (hk : k < L.length), j ≠ k → Disjoint L[j] L[k]
  two_le : ∀ (k : ℕ) (hk : k < L.length), 2 ≤ L[k].card

section Recon

variable {n : ℕ} {L : List (Finset ℕ)}

private theorem isChild_add_iff {y k : ℕ} (hk : k < L.length) :
    IsChild n L y (n + k) ↔ y ∈ L[k] := by
  constructor
  · rintro ⟨k', hk', heq, hy⟩
    obtain rfl : k = k' := by omega
    exact hy
  · intro hy
    exact ⟨k, hk, rfl, hy⟩

private theorem exists_isChild_iff {y : ℕ} : (∃ x, IsChild n L y x) ↔ ∃ B ∈ L, y ∈ B := by
  constructor
  · rintro ⟨x, k, hk, -, hy⟩
    exact ⟨L[k], List.getElem_mem hk, hy⟩
  · rintro ⟨B, hB, hy⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
    exact ⟨n + k, k, hk, rfl, hy⟩

private theorem ValidBlocks.isChild_lt (hV : ValidBlocks n L) {y x : ℕ} (h : IsChild n L y x) :
    y < x := by
  obtain ⟨k, hk, rfl, hy⟩ := h
  exact Finset.mem_range.mp (hV.sub k hk hy)

private theorem ValidBlocks.rightUnique (hV : ValidBlocks n L) :
    Relator.RightUnique (IsChild n L) := by
  rintro y x₁ x₂ ⟨k₁, hk₁, rfl, h₁⟩ ⟨k₂, hk₂, rfl, h₂⟩
  by_contra hne
  have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
  exact Finset.disjoint_left.mp (hV.disj k₁ k₂ hk₁ hk₂ hk) h₁ h₂

private theorem mem_cl {x i : ℕ} :
    i ∈ cl n L x ↔ i < n ∧ Relation.ReflTransGen (IsChild n L) i x := by
  simp [cl]

private theorem cl_of_lt {x : ℕ} (hx : x < n) : cl n L x = {x} := by
  ext i
  rw [mem_cl, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    rcases h.cases_tail with h | ⟨c, -, k, hk, rfl, -⟩
    · exact h.symm
    · omega
  · rintro rfl
    exact ⟨hx, Relation.ReflTransGen.refl⟩

private theorem cl_add {k : ℕ} (hk : k < L.length) :
    cl n L (n + k) = L[k].biUnion (cl n L) := by
  ext i
  simp only [Finset.mem_biUnion, mem_cl]
  constructor
  · rintro ⟨hi, h⟩
    rcases h.cases_tail with h | ⟨c, hic, hc⟩
    · omega
    · exact ⟨c, (isChild_add_iff hk).mp hc, hi, hic⟩
  · rintro ⟨c, hc, hi, hic⟩
    exact ⟨hi, hic.tail ((isChild_add_iff hk).mpr hc)⟩

private theorem cl_subset_of_rtg {x y : ℕ} (h : Relation.ReflTransGen (IsChild n L) x y) :
    cl n L x ⊆ cl n L y := fun i hi => by
  rw [mem_cl] at hi ⊢
  exact ⟨hi.1, hi.2.trans h⟩

private theorem ValidBlocks.cl_nonempty (hV : ValidBlocks n L) :
    ∀ x, x < n + L.length → (cl n L x).Nonempty := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases hxn : x < n
    · rw [cl_of_lt hxn]
      exact Finset.singleton_nonempty x
    · obtain ⟨k, rfl⟩ : ∃ k, x = n + k := ⟨x - n, by omega⟩
      have hk : k < L.length := by omega
      obtain ⟨c, hc⟩ : L[k].Nonempty := Finset.card_pos.mp (by have := hV.two_le k hk; omega)
      have hclt : c < n + k := Finset.mem_range.mp (hV.sub k hk hc)
      obtain ⟨i, hi⟩ := ih c hclt (by omega)
      exact ⟨i, by rw [cl_add hk]; exact Finset.mem_biUnion.mpr ⟨c, hc, hi⟩⟩

private theorem ValidBlocks.rtg_total (hV : ValidBlocks n L) {x y i : ℕ} (hx : i ∈ cl n L x)
    (hy : i ∈ cl n L y) :
    Relation.ReflTransGen (IsChild n L) x y ∨ Relation.ReflTransGen (IsChild n L) y x :=
  Relation.ReflTransGen.total_of_right_unique hV.rightUnique (mem_cl.mp hx).2 (mem_cl.mp hy).2

/-- If `x` reaches `y` and `x ≠ y`, then the parent of `x` reaches `y`. -/
private theorem ValidBlocks.parent_rtg (hV : ValidBlocks n L) {x y p : ℕ}
    (h : Relation.ReflTransGen (IsChild n L) x y) (hxy : x ≠ y) (hp : IsChild n L x p) :
    Relation.ReflTransGen (IsChild n L) p y := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
  · exact absurd h.symm hxy
  · obtain ⟨d, hxd, hdy⟩ := Relation.TransGen.head'_iff.mp h
    obtain rfl := hV.rightUnique hxd hp
    exact hdy

private theorem ValidBlocks.disjoint_cl_of_isChild (hV : ValidBlocks n L) {a b x : ℕ}
    (ha : IsChild n L a x) (hb : IsChild n L b x) (hab : a ≠ b) :
    Disjoint (cl n L a) (cl n L b) := by
  rw [Finset.disjoint_left]
  intro i hia hib
  -- a chain of children only goes up
  have hle : IsChild n L ≤ (· ≤ ·) := fun _ _ h => (hV.isChild_lt h).le
  rcases hV.rtg_total hia hib with h | h
  · have h1 := Relation.reflTransGen_le_of_le hle _ _ (hV.parent_rtg h hab ha)
    have h2 := hV.isChild_lt hb
    omega
  · have h1 := Relation.reflTransGen_le_of_le hle _ _ (hV.parent_rtg h (Ne.symm hab) hb)
    have h2 := hV.isChild_lt ha
    omega

private theorem ValidBlocks.cl_ssubset (hV : ValidBlocks n L) {a x : ℕ} (ha : IsChild n L a x) :
    cl n L a ⊂ cl n L x := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨cl_subset_of_rtg (Relation.ReflTransGen.single ha),
    fun heq => ?_⟩
  obtain ⟨k, hk, rfl, hak⟩ := ha
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (hV.two_le k hk) a
  have hbc : IsChild n L b (n + k) := ⟨k, hk, rfl, hb⟩
  obtain ⟨i, hi⟩ := hV.cl_nonempty b (by have := hV.isChild_lt hbc; omega)
  have hib : i ∈ cl n L (n + k) := cl_subset_of_rtg (Relation.ReflTransGen.single hbc) hi
  rw [← heq] at hib
  exact Finset.disjoint_left.mp
    (hV.disjoint_cl_of_isChild ⟨k, hk, rfl, hak⟩ hbc (Ne.symm hba)) hib hi

private theorem ValidBlocks.cl_injOn (hV : ValidBlocks n L) :
    Set.InjOn (cl n L) (Finset.range (n + L.length) : Set ℕ) := by
  intro x hx y hy heq
  obtain ⟨i, hi⟩ := hV.cl_nonempty x (Finset.mem_range.mp hx)
  have hi' : i ∈ cl n L y := heq ▸ hi
  by_contra hne
  rcases hV.rtg_total hi hi' with h | h
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
    · exact hne h.symm
    · obtain ⟨d, hxd, hdy⟩ := Relation.TransGen.head'_iff.mp h
      have h1 := hV.cl_ssubset hxd
      rw [heq] at h1
      exact ssubset_irrefl _ (h1.trans_subset (cl_subset_of_rtg hdy))
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
    · exact hne h
    · obtain ⟨d, hyd, hdx⟩ := Relation.TransGen.head'_iff.mp h
      have h1 := hV.cl_ssubset hyd
      rw [← heq] at h1
      exact ssubset_irrefl _ (h1.trans_subset (cl_subset_of_rtg hdx))

private theorem ValidBlocks.one_lt_card_cl (hV : ValidBlocks n L) {x : ℕ}
    (hx : x < n + L.length) (hnx : n ≤ x) : 1 < (cl n L x).card := by
  obtain ⟨k, rfl⟩ : ∃ k, x = n + k := ⟨x - n, by omega⟩
  have hk : k < L.length := by omega
  obtain ⟨c, hc⟩ : L[k].Nonempty := Finset.card_pos.mp (by have := hV.two_le k hk; omega)
  have hcc : IsChild n L c (n + k) := ⟨k, hk, rfl, hc⟩
  have h1 := Finset.card_lt_card (hV.cl_ssubset hcc)
  have h2 := (hV.cl_nonempty c (by have := hV.isChild_lt hcc; omega)).card_pos
  omega

private theorem ValidBlocks.isPhylogeneticForest (hV : ValidBlocks n L) :
    IsPhylogeneticForest (Finset.range n) (recon n L) := by
  refine ⟨fun C hC => ?_, fun x hx => ?_, fun C hC D hD => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨hV.cl_nonempty x (Finset.mem_range.mp hx),
      fun i hi => Finset.mem_range.mpr (mem_cl.mp hi).1⟩
  · have hxn := Finset.mem_range.mp hx
    exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), cl_of_lt hxn⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hD
    by_cases h : (cl n L x ∩ cl n L y).Nonempty
    · obtain ⟨i, hi⟩ := h
      rw [Finset.mem_inter] at hi
      rcases hV.rtg_total hi.1 hi.2 with h | h
      · exact Or.inl (cl_subset_of_rtg h)
      · exact Or.inr (Or.inl (cl_subset_of_rtg h))
    · exact Or.inr (Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp h)))

private theorem ValidBlocks.childClusters_recon (hV : ValidBlocks n L) {k : ℕ}
    (hk : k < L.length) : childClusters (recon n L) (cl n L (n + k)) = L[k].image (cl n L) := by
  ext D
  rw [mem_childClusters, Finset.mem_image]
  constructor
  · rintro ⟨hD, hDsub, hmax⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨i, hi⟩ := hV.cl_nonempty w (Finset.mem_range.mp hw)
    rcases hV.rtg_total hi (hDsub.subset hi) with h | h
    · rcases h.cases_tail with h | ⟨c, hwc, hc⟩
      · rw [h] at hDsub
        exact absurd hDsub (ssubset_irrefl _)
      · refine ⟨c, (isChild_add_iff hk).mp hc, ?_⟩
        by_contra hne
        have hss : cl n L w ⊂ cl n L c :=
          Finset.ssubset_iff_subset_ne.mpr ⟨cl_subset_of_rtg hwc, Ne.symm hne⟩
        refine hmax (cl n L c) (Finset.mem_image.mpr ⟨c, ?_, rfl⟩) hss (hV.cl_ssubset hc)
        exact Finset.mem_range.mpr (by have := hV.isChild_lt hc; omega)
    · exact absurd (hDsub.trans_subset (cl_subset_of_rtg h)) (ssubset_irrefl _)
  · rintro ⟨c, hc, rfl⟩
    have hcc : IsChild n L c (n + k) := (isChild_add_iff hk).mpr hc
    have hclt := hV.isChild_lt hcc
    refine ⟨Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr (by omega), rfl⟩,
      hV.cl_ssubset hcc, fun E hE hcE hEx => ?_⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨i, hi⟩ := hV.cl_nonempty c (by omega)
    rcases hV.rtg_total hi (hcE.subset hi) with h | h
    · by_cases hcw : c = w
      · subst hcw
        exact ssubset_irrefl _ hcE
      · exact ssubset_irrefl _ (hEx.trans_subset (cl_subset_of_rtg (hV.parent_rtg h hcw hcc)))
    · exact ssubset_irrefl _ (hcE.trans_subset (cl_subset_of_rtg h))

private theorem ValidBlocks.maximal_iff (hV : ValidBlocks n L) {x : ℕ}
    (hx : x < n + L.length) :
    (∀ E ∈ recon n L, ¬cl n L x ⊂ E) ↔ ∀ B ∈ L, x ∉ B := by
  constructor
  · intro h B hB hxB
    obtain ⟨y, hxy⟩ := (exists_isChild_iff (n := n)).mpr ⟨B, hB, hxB⟩
    obtain ⟨k, hk, rfl, hxk⟩ := hxy
    exact h (cl n L (n + k)) (Finset.mem_image.mpr ⟨n + k, Finset.mem_range.mpr (by omega), rfl⟩)
      (hV.cl_ssubset ⟨k, hk, rfl, hxk⟩)
  · intro h E hE hss
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨i, hi⟩ := hV.cl_nonempty x hx
    rcases hV.rtg_total hi (hss.subset hi) with h' | h'
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h' with h' | h'
      · subst h'
        exact ssubset_irrefl _ hss
      · obtain ⟨d, hxd, -⟩ := Relation.TransGen.head'_iff.mp h'
        obtain ⟨B, hB, hxB⟩ := exists_isChild_iff.mp ⟨d, hxd⟩
        exact h B hB hxB
    · exact ssubset_irrefl _ (hss.trans_subset (cl_subset_of_rtg h'))

end Recon

/-! ### The labelling order and the sibling sets of the forest of a block list -/

/-- The internal vertices `n, …, n + |L| - 1` of the forest of `L`, in order. -/
private noncomputable def reconOrder (n : ℕ) (L : List (Finset ℕ)) : List (Finset ℕ) :=
  (List.range L.length).map fun k => cl n L (n + k)

/-- The blocks of the set partition of a block list: the blocks of the list, and the singletons
of the other numbers below `n + (|L| - 1)`. -/
private def blocksOf (n : ℕ) (L : List (Finset ℕ)) : Finset (Finset ℕ) :=
  L.toFinset ∪ ((Finset.range (n + (L.length - 1))).filter fun x => ∀ B ∈ L, x ∉ B).image
    fun x => {x}

section ReconOrder

variable {n : ℕ} {L : List (Finset ℕ)}

private theorem length_reconOrder : (reconOrder n L).length = L.length := by
  simp [reconOrder]

private theorem getElem_reconOrder {k : ℕ} (hk : k < (reconOrder n L).length) :
    (reconOrder n L)[k] = cl n L (n + k) := by
  simp [reconOrder]

private theorem mem_reconOrder {C : Finset ℕ} :
    C ∈ reconOrder n L ↔ ∃ k < L.length, cl n L (n + k) = C := by
  simp [reconOrder]

private theorem ValidBlocks.nodup_reconOrder (hV : ValidBlocks n L) :
    (reconOrder n L).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb heq => ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  have := hV.cl_injOn (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) heq
  omega

private theorem ValidBlocks.vertexLabel_cl (hV : ValidBlocks n L) {x : ℕ}
    (hx : x < n + L.length) : vertexLabel n (reconOrder n L) (cl n L x) = x := by
  by_cases hxn : x < n
  · have hnot : cl n L x ∉ reconOrder n L := by
      intro h
      obtain ⟨k, hk, heq⟩ := mem_reconOrder.mp h
      have := hV.cl_injOn (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hx)) heq
      omega
    rw [cl_of_lt hxn] at hnot ⊢
    simp [vertexLabel, hnot]
  · obtain ⟨k, rfl⟩ : ∃ k, x = n + k := ⟨x - n, by omega⟩
    have hk : k < (reconOrder n L).length := by rw [length_reconOrder]; omega
    have hmem : cl n L (n + k) ∈ reconOrder n L := mem_reconOrder.mpr ⟨k, by omega, rfl⟩
    have hidx : (reconOrder n L).idxOf (cl n L (n + k)) = k := by
      rw [← getElem_reconOrder hk]
      exact List.Nodup.idxOf_getElem hV.nodup_reconOrder k hk
    simp [vertexLabel, hmem, hidx]

private theorem ValidBlocks.map_reconOrder (hV : ValidBlocks n L) :
    (reconOrder n L).map (fun C => (childClusters (recon n L) C).image
      (vertexLabel n (reconOrder n L))) = L := by
  apply List.ext_getElem (by simp [length_reconOrder])
  intro k h1 h2
  rw [List.getElem_map, getElem_reconOrder, hV.childClusters_recon h2, Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := L[k])]
  apply Finset.image_congr
  intro y hy
  have := Finset.mem_range.mp (hV.sub k h2 hy)
  exact hV.vertexLabel_cl (by omega)

private theorem ValidBlocks.isLabellingOrder_reconOrder (hV : ValidBlocks n L)
    (hG : IsGreedyOrder n L) : IsLabellingOrder n (recon n L) (reconOrder n L) := by
  refine ⟨hV.nodup_reconOrder, fun C => ?_, by rw [hV.map_reconOrder]; exact hG⟩
  rw [mem_reconOrder]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Finset.mem_image.mpr ⟨n + k, Finset.mem_range.mpr (by omega), rfl⟩,
      hV.one_lt_card_cl (by omega) (by omega)⟩
  · rintro ⟨hC, hcard⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    have hx' := Finset.mem_range.mp hx
    by_cases hxn : x < n
    · rw [cl_of_lt hxn] at hcard
      simp at hcard
    · exact ⟨x - n, by omega, by congr 1; omega⟩

private theorem getLast?_reconOrder :
    (reconOrder n L).getLast? =
      if L.length = 0 then none else some (cl n L (n + (L.length - 1))) := by
  rw [List.getLast?_eq_getElem?]
  split_ifs with h
  · simp [length_reconOrder, h]
  · rw [List.getElem?_eq_getElem (by rw [length_reconOrder]; omega)]
    simp [getElem_reconOrder, length_reconOrder]

private theorem ValidBlocks.siblingBlocks_recon (hV : ValidBlocks n L) :
    siblingBlocks n (recon n L) (reconOrder n L) = blocksOf n L := by
  unfold siblingBlocks blocksOf
  congr 1
  · have h := hV.map_reconOrder
    ext B
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨C, hC, rfl⟩
      have := List.mem_map_of_mem (f := fun C => (childClusters (recon n L) C).image
        (vertexLabel n (reconOrder n L))) hC
      rwa [h] at this
    · intro hB
      rw [← h] at hB
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
      exact ⟨C, hC, rfl⟩
  · ext Z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨R, ⟨hR, hmax, hlast⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hR
      have hx' := Finset.mem_range.mp hx
      refine ⟨x, ⟨?_, (hV.maximal_iff hx').mp hmax⟩, by rw [hV.vertexLabel_cl hx']⟩
      by_contra hge
      have hℓ : L.length ≠ 0 := by
        intro h0
        rw [h0] at hx'
        omega
      have hxeq : x = n + (L.length - 1) := by omega
      apply hlast
      rw [getLast?_reconOrder, hxeq]
      simp [hℓ]
    · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
      have hx' : x < n + L.length := by omega
      refine ⟨cl n L x, ⟨Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx', rfl⟩,
        (hV.maximal_iff hx').mpr hnot, ?_⟩, by rw [hV.vertexLabel_cl hx']⟩
      rw [getLast?_reconOrder]
      split_ifs with hℓ
      · simp
      · intro h
        have heq : cl n L (n + (L.length - 1)) = cl n L x := Option.some.inj h
        have := hV.cl_injOn (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hx')) heq
        omega

private theorem mem_blocksOf {B : Finset ℕ} :
    B ∈ blocksOf n L ↔
      B ∈ L ∨ ∃ x < n + (L.length - 1), (∀ B' ∈ L, x ∉ B') ∧ B = {x} := by
  simp only [blocksOf, Finset.mem_union, List.mem_toFinset, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro (h | ⟨x, ⟨hx, hnot⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, hnot, rfl⟩
  · rintro (h | ⟨x, hx, hnot, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, ⟨hx, hnot⟩, rfl⟩

private theorem ValidBlocks.blocksOf_spec (hV : ValidBlocks n L) :
    ((blocksOf n L : Set (Finset ℕ)).PairwiseDisjoint id) ∧ ∅ ∉ blocksOf n L ∧
      (blocksOf n L).sup id = Finset.range (n + (L.length - 1)) := by
  refine ⟨fun B hB B' hB' hne => ?_, fun h => ?_, ?_⟩
  · rw [Finset.mem_coe, mem_blocksOf] at hB hB'
    change Disjoint B B'
    rcases hB with hB | ⟨x, -, hx, rfl⟩ <;> rcases hB' with hB' | ⟨y, -, hy, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB'
      exact hV.disj j k hj hk fun h => hne (by subst h; rfl)
    · exact Finset.disjoint_singleton_right.mpr (hy _ hB)
    · exact Finset.disjoint_singleton_left.mpr (hx _ hB')
    · exact Finset.disjoint_singleton.mpr fun h => hne (by rw [h])
  · rcases mem_blocksOf.mp h with h | ⟨x, -, -, h⟩
    · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem h
      have := hV.two_le k hk
      rw [hkeq] at this
      simp at this
    · exact Finset.singleton_ne_empty x h.symm
  · ext x
    rw [Finset.mem_sup, Finset.mem_range]
    constructor
    · rintro ⟨B, hB, hxB⟩
      rcases mem_blocksOf.mp hB with hB | ⟨y, hy, -, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
        have := Finset.mem_range.mp (hV.sub k hk hxB)
        omega
      · rw [id, Finset.mem_singleton] at hxB
        omega
    · intro hx
      by_cases h : ∃ B ∈ L, x ∈ B
      · obtain ⟨B, hB, hxB⟩ := h
        exact ⟨B, mem_blocksOf.mpr (Or.inl hB), hxB⟩
      · push Not at h
        exact ⟨{x}, mem_blocksOf.mpr (Or.inr ⟨x, hx, h, rfl⟩), Finset.mem_singleton_self x⟩

end ReconOrder

/-! ### From a forest to its block list and back -/

section ForestBlocks

variable {n : ℕ} {H : Finset (Finset ℕ)} {ord : List (Finset ℕ)}

/-- The children label sets of a labelled forest, along the labelling order. -/
private def blockList (n : ℕ) (H : Finset (Finset ℕ)) (ord : List (Finset ℕ)) :
    List (Finset ℕ) :=
  ord.map fun C => (childClusters H C).image (vertexLabel n ord)

private theorem vertexLabel_of_mem (hnd : ord.Nodup) {k : ℕ} (hk : k < ord.length) :
    vertexLabel n ord ord[k] = n + k := by
  simp [vertexLabel, List.getElem_mem, List.Nodup.idxOf_getElem hnd k hk]

private theorem vertexLabel_singleton (ho : IsLabellingOrder n H ord) (x : ℕ) :
    vertexLabel n ord {x} = x := by
  have : ({x} : Finset ℕ) ∉ ord := fun h => by simpa using ((ho.2.1 _).mp h).2
  simp [vertexLabel, this]

private theorem vertexLabel_lt (hF : IsPhylogeneticForest (Finset.range n) H)
    (ho : IsLabellingOrder n H ord) {D : Finset ℕ} (hD : D ∈ H) :
    vertexLabel n ord D < n + ord.length := by
  by_cases hDo : D ∈ ord
  · have := List.idxOf_lt_length_of_mem hDo
    simp only [vertexLabel, hDo, ↓reduceIte]
    omega
  · have hcard : D.card ≤ 1 := by
      by_contra h
      exact hDo ((ho.2.1 D).mpr ⟨hD, by omega⟩)
    obtain ⟨x, hx, rfl⟩ := hF.eq_singleton_of_card_le_one hD hcard
    rw [vertexLabel_singleton ho]
    have := Finset.mem_range.mp hx
    omega

private theorem vertexLabel_injOn (hF : IsPhylogeneticForest (Finset.range n) H)
    (ho : IsLabellingOrder n H ord) : Set.InjOn (vertexLabel n ord) H := by
  intro D hD D' hD' heq
  have leaf : ∀ E ∈ H, E ∉ ord → ∃ x < n, E = {x} := fun E hE hEo => by
    have hcard : E.card ≤ 1 := by
      by_contra h
      exact hEo ((ho.2.1 E).mpr ⟨hE, by omega⟩)
    obtain ⟨x, hx, rfl⟩ := hF.eq_singleton_of_card_le_one hE hcard
    exact ⟨x, Finset.mem_range.mp hx, rfl⟩
  by_cases hDo : D ∈ ord <;> by_cases hD'o : D' ∈ ord
  · simp only [vertexLabel, hDo, hD'o, ↓reduceIte, Nat.add_left_cancel_iff] at heq
    exact (List.idxOf_inj hDo).mp heq
  · obtain ⟨x, hx, rfl⟩ := leaf D' hD' hD'o
    rw [vertexLabel_singleton ho] at heq
    simp only [vertexLabel, hDo, ↓reduceIte] at heq
    omega
  · obtain ⟨x, hx, rfl⟩ := leaf D hD hDo
    rw [vertexLabel_singleton ho] at heq
    simp only [vertexLabel, hD'o, ↓reduceIte] at heq
    omega
  · obtain ⟨x, hx, rfl⟩ := leaf D hD hDo
    obtain ⟨y, hy, rfl⟩ := leaf D' hD' hD'o
    rw [vertexLabel_singleton ho, vertexLabel_singleton ho] at heq
    rw [heq]

private theorem length_blockList : (blockList n H ord).length = ord.length := by
  simp [blockList]

private theorem getElem_blockList {k : ℕ} (hk : k < (blockList n H ord).length) :
    (blockList n H ord)[k] =
      (childClusters H (ord[k]'(by simpa [length_blockList] using hk))).image
        (vertexLabel n ord) := by
  simp [blockList]

private theorem validBlocks_blockList (hF : IsPhylogeneticForest (Finset.range n) H)
    (ho : IsLabellingOrder n H ord) : ValidBlocks n (blockList n H ord) := by
  have hmem : ∀ k (hk : k < ord.length), ord[k] ∈ H ∧ 1 < ord[k].card :=
    fun k hk => (ho.2.1 _).mp (List.getElem_mem hk)
  refine ⟨fun k hk => ?_, fun j k hj hk hjk => ?_, fun k hk => ?_⟩
  · have := (ho.2.2 k (by simpa [length_blockList] using hk)).1
    simpa [blockList] using this
  · rw [getElem_blockList, getElem_blockList, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨D₂, hD₂, heq⟩ := Finset.mem_image.mp hx₂
    have hjo : j < ord.length := by simpa [length_blockList] using hj
    have hko : k < ord.length := by simpa [length_blockList] using hk
    have hD : D₂ = D₁ := vertexLabel_injOn hF ho (mem_childClusters.mp hD₂).1
      (mem_childClusters.mp hD₁).1 heq
    subst hD
    have := hF.parent_unique (hmem j hjo).1 (hmem k hko).1 hD₁ hD₂
    exact hjk ((List.Nodup.getElem_inj_iff ho.1).mp this)
  · have hko : k < ord.length := by simpa [length_blockList] using hk
    rw [getElem_blockList, Finset.card_image_of_injOn]
    · exact hF.two_le_card_childClusters (hmem k hko).1 (hmem k hko).2
    · exact (vertexLabel_injOn hF ho).mono fun D hD => (mem_childClusters.mp hD).1

private theorem isGreedyOrder_blockList (ho : IsLabellingOrder n H ord) :
    IsGreedyOrder n (blockList n H ord) := ho.2.2

private theorem cl_vertexLabel (hF : IsPhylogeneticForest (Finset.range n) H)
    (ho : IsLabellingOrder n H ord) :
    ∀ x, ∀ D ∈ H, vertexLabel n ord D = x → cl n (blockList n H ord) x = D := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro D hD hx
    by_cases hDo : D ∈ ord
    · have hk : ord.idxOf D < ord.length := List.idxOf_lt_length_of_mem hDo
      have hx' : x = n + ord.idxOf D := by rw [← hx]; simp [vertexLabel, hDo]
      have hkL : ord.idxOf D < (blockList n H ord).length := by
        rwa [length_blockList]
      have hord : ord[ord.idxOf D] = D := List.getElem_idxOf hk
      rw [hx', cl_add hkL, getElem_blockList, Finset.image_biUnion]
      simp only [hord]
      have hcard : 1 < D.card := ((ho.2.1 D).mp hDo).2
      conv_rhs => rw [← hF.biUnion_childClusters hD hcard]
      refine Finset.biUnion_congr rfl fun E hE => ?_
      refine ih (vertexLabel n ord E) ?_ E (mem_childClusters.mp hE).1 rfl
      have hsub := (isGreedyOrder_blockList ho (ord.idxOf D) hkL).1
      rw [getElem_blockList] at hsub
      simp only [hord] at hsub
      have := Finset.mem_range.mp (hsub (Finset.mem_image_of_mem _ hE))
      omega
    · have hcard : D.card ≤ 1 := by
        by_contra h
        exact hDo ((ho.2.1 D).mpr ⟨hD, by omega⟩)
      obtain ⟨i, hi, rfl⟩ := hF.eq_singleton_of_card_le_one hD hcard
      rw [vertexLabel_singleton ho] at hx
      rw [← hx, cl_of_lt (Finset.mem_range.mp hi)]

private theorem recon_blockList (hF : IsPhylogeneticForest (Finset.range n) H)
    (ho : IsLabellingOrder n H ord) : recon n (blockList n H ord) = H := by
  ext C
  simp only [recon, Finset.mem_image, Finset.mem_range, length_blockList]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hxn : x < n
    · have hD : {x} ∈ H := hF.2.1 x (Finset.mem_range.mpr hxn)
      rw [cl_vertexLabel hF ho x {x} hD (vertexLabel_singleton ho x)]
      exact hD
    · obtain ⟨k, rfl⟩ : ∃ k, x = n + k := ⟨x - n, by omega⟩
      have hk : k < ord.length := by omega
      have hD : ord[k] ∈ H := ((ho.2.1 _).mp (List.getElem_mem hk)).1
      rw [cl_vertexLabel hF ho (n + k) ord[k] hD (vertexLabel_of_mem ho.1 hk)]
      exact hD
  · intro hC
    exact ⟨vertexLabel n ord C, vertexLabel_lt hF ho hC, cl_vertexLabel hF ho _ C hC rfl⟩

/-- The sibling blocks of a forest are the blocks of its block list. -/
private theorem siblingBlocks_eq_blocksOf (hF : IsPhylogeneticForest (Finset.range n) H)
    (ho : IsLabellingOrder n H ord) :
    siblingBlocks n H ord = blocksOf n (blockList n H ord) := by
  have hV := validBlocks_blockList hF ho
  have hrec := recon_blockList hF ho
  have ho' := hV.isLabellingOrder_reconOrder (isGreedyOrder_blockList ho)
  rw [hrec] at ho'
  have hord : reconOrder n (blockList n H ord) = ord := ho'.eq ho
  have := hV.siblingBlocks_recon
  rwa [hrec, hord] at this

end ForestBlocks

/-! ### The sibling-set partition -/

-- For a forest, the sibling sets are pairwise disjoint, nonempty and cover the labels
-- `0, …, n + (ℓ - 1) - 1`, so `siblingPartition` below can package them as a partition.
theorem siblingBlocks_spec {n : ℕ} {H : Finset (Finset ℕ)}
    (hF : IsPhylogeneticForest (Finset.range n) H) :
    ((siblingBlocks n H (labellingOrder n H) : Set (Finset ℕ)).PairwiseDisjoint id) ∧
      ∅ ∉ siblingBlocks n H (labellingOrder n H) ∧
      (siblingBlocks n H (labellingOrder n H)).sup id =
        Finset.range (n + ((labellingOrder n H).length - 1)) := by
  have ho := isLabellingOrder_labellingOrder hF
  rw [siblingBlocks_eq_blocksOf hF ho]
  have := (validBlocks_blockList hF ho).blocksOf_spec
  rwa [length_blockList] at this

/-- **The sibling-set partition of a forest.** Let $H$ be a forest on $\{0, \dots, n - 1\}$ (a
family of nonempty subsets of $\{0, \dots, n - 1\}$, the clusters of the vertices, that contains
every singleton and any two of whose members are nested or disjoint) with $\ell$ internal
vertices (members with at least two elements). Label its leaves $\{i\}$ by $i$ and its internal
vertices by $n, n + 1, \dots, n + \ell - 1$ along its Erdős–Székely and Diaconis–Holmes
labelling order, in which, one vertex at a time, among the unlabelled internal vertices whose
children are all labelled, the one with the lowest labelled child comes next; the last one is
the vertex the labelling leaves unlabelled. Its sibling-set partition is the partition of
$\{0, \dots, t - 1\}$, with $t = n + \ell - 1$ when $\ell \ge 1$ and $t = n$ when $\ell = 0$,
whose blocks are: for each internal vertex, the set of labels of its children (a sibling set);
and for each root of the forest (maximal member) other than the last vertex of the labelling
order, the singleton of its label. When $H$ is not a forest on $\{0, \dots, n - 1\}$, the value
is the partition of the empty set.

Source: [A. Francis and P. D. Jarvis, *Brauer and partition diagram models for phylogenetic
trees and forests* (Section 6.1, p. 14, and proof of Theorem 6.5, p. 18)][francis2022brauer]. -/
noncomputable def siblingPartition (n : ℕ) (H : Finset (Finset ℕ)) :
    (t : ℕ) × Finpartition (Finset.range t) :=
  open Classical in
  if h : IsPhylogeneticForest (Finset.range n) H then
    ⟨n + ((labellingOrder n H).length - 1),
      { parts := siblingBlocks n H (labellingOrder n H)
        supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr (siblingBlocks_spec h).1
        sup_parts := (siblingBlocks_spec h).2.2
        bot_notMem := (siblingBlocks_spec h).2.1 }⟩
  else ⟨0, ⊥⟩

/-- **The forest–partition correspondence.** For a natural number $n$ and a family $H$ of finite
sets of natural numbers: when no member of $H$ has two or more elements (for a forest on
$\{0, \dots, n - 1\}$, the trivial forest, every tree of which is a single leaf), the
all-singleton partition of $\{0, \dots, n - 2\}$ (the partition of the empty set when
$n \le 1$). Otherwise, when $H$ is a forest on $\{0, \dots, n - 1\}$ (a family of nonempty
subsets that contains every singleton and any two of whose members are nested or disjoint), its
sibling-set partition with leaves $0, \dots, n - 1$: the partition of $\{0, \dots, t - 1\}$,
$t = n + \ell - 1$ for $\ell$ internal vertices, whose blocks are the label sets of the children
of each internal vertex and the singletons of the labels of the roots other than the unlabelled
vertex, with leaves $\{i\}$ labelled $i$ and internal vertices labelled $n, n + 1, \dots$ in the
Erdős–Székely and Diaconis–Holmes order (the lowest labelled child first) and the last of them
left unlabelled; and for any other family, the partition of the empty set.

Source: derived here. -/
noncomputable def forestPartition (n : ℕ) (H : Finset (Finset ℕ)) :
    (t : ℕ) × Finpartition (Finset.range t) :=
  open Classical in
  if ∀ C ∈ H, C.card ≤ 1 then ⟨n - 1, ⊥⟩ else siblingPartition n H

section Main

variable {n : ℕ} {H : Finset (Finset ℕ)}

private theorem sigma_eq_iff {p q : (t : ℕ) × Finpartition (Finset.range t)} :
    p = q ↔ p.1 = q.1 ∧ p.2.parts = q.2.parts := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · obtain ⟨t, π⟩ := p
    obtain ⟨t', π'⟩ := q
    rintro ⟨h1, h2⟩
    simp only at h1 h2
    subst h1
    rw [Finpartition.ext h2]

private theorem siblingPartition_fst (hF : IsPhylogeneticForest (Finset.range n) H) :
    (siblingPartition n H).1 = n + ((labellingOrder n H).length - 1) := by
  unfold siblingPartition
  rw [dite_eq_left hF]

private theorem siblingPartition_parts (hF : IsPhylogeneticForest (Finset.range n) H) :
    (siblingPartition n H).2.parts = siblingBlocks n H (labellingOrder n H) := by
  unfold siblingPartition
  rw [dite_eq_left hF]

private theorem ValidBlocks.nodup {L : List (Finset ℕ)} (hV : ValidBlocks n L) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro j k hjk
  by_contra hne
  have hd := hV.disj j k j.2 k.2 (fun h => hne (Fin.ext h))
  simp only at hjk
  rw [hjk, disjoint_self, Finset.bot_eq_empty] at hd
  have := hV.two_le k k.2
  rw [hd] at this
  simp at this

private theorem ValidBlocks.filter_blocksOf {L : List (Finset ℕ)} (hV : ValidBlocks n L) :
    (blocksOf n L).filter (fun B => 1 < B.card) = L.toFinset := by
  ext B
  rw [Finset.mem_filter, mem_blocksOf, List.mem_toFinset]
  constructor
  · rintro ⟨h | ⟨x, -, -, rfl⟩, hcard⟩
    · exact h
    · simp at hcard
  · intro hB
    refine ⟨Or.inl hB, ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
    have := hV.two_le k hk
    omega

private theorem ValidBlocks.card_filter_blocksOf {L : List (Finset ℕ)} (hV : ValidBlocks n L) :
    ((blocksOf n L).filter (fun B => 1 < B.card)).card = L.length := by
  rw [hV.filter_blocksOf, List.toFinset_card_of_nodup hV.nodup]

/-- A forest with its block list. -/
private theorem forest_data (hF : IsPhylogeneticForest (Finset.range n) H) :
    ValidBlocks n (blockList n H (labellingOrder n H)) ∧
      IsGreedyOrder n (blockList n H (labellingOrder n H)) ∧
      recon n (blockList n H (labellingOrder n H)) = H ∧
      (blockList n H (labellingOrder n H)).length = (labellingOrder n H).length ∧
      (siblingPartition n H).1 = n + ((labellingOrder n H).length - 1) ∧
      (siblingPartition n H).2.parts = blocksOf n (blockList n H (labellingOrder n H)) := by
  have ho := isLabellingOrder_labellingOrder hF
  refine ⟨validBlocks_blockList hF ho, isGreedyOrder_blockList ho, recon_blockList hF ho,
    length_blockList, siblingPartition_fst hF, ?_⟩
  rw [siblingPartition_parts hF, siblingBlocks_eq_blocksOf hF ho]

private theorem labellingOrder_ne_nil (hF : IsPhylogeneticForest (Finset.range n) H)
    (hnt : ¬∀ C ∈ H, C.card ≤ 1) : labellingOrder n H ≠ [] := by
  push Not at hnt
  obtain ⟨C, hC, hcard⟩ := hnt
  have := ((isLabellingOrder_labellingOrder hF).2.1 C).mpr ⟨hC, hcard⟩
  intro h
  rw [h] at this
  simp at this

private theorem isLabellingOrder_nil (htriv : ∀ C ∈ H, C.card ≤ 1) : IsLabellingOrder n H [] := by
  refine ⟨List.nodup_nil, fun C => ?_, fun k hk => by simp at hk⟩
  simp only [List.not_mem_nil, false_iff, not_and, not_lt]
  exact fun hC => htriv C hC

private theorem isPhylogeneticForest_singletons (n : ℕ) :
    IsPhylogeneticForest (Finset.range n) ((Finset.range n).image fun x => {x}) := by
  refine ⟨fun C hC => ?_, fun x hx => Finset.mem_image_of_mem _ hx, fun C hC D hD => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hx⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hD
    by_cases h : x = y
    · subst h
      exact Or.inl le_rfl
    · exact Or.inr (Or.inr (Finset.disjoint_singleton.mpr h))

private theorem eq_singletons_of_trivial (hF : IsPhylogeneticForest (Finset.range n) H)
    (htriv : ∀ C ∈ H, C.card ≤ 1) : H = (Finset.range n).image fun x => {x} := by
  ext C
  constructor
  · intro hC
    obtain ⟨x, hx, rfl⟩ := hF.eq_singleton_of_card_le_one hC (htriv C hC)
    exact Finset.mem_image_of_mem _ hx
  · intro hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    exact hF.2.1 x hx

private theorem parts_bot_eq (t : ℕ) :
    (⊥ : Finpartition (Finset.range t)).parts = (Finset.range t).image fun x => {x} := by
  rw [Finpartition.parts_bot, Finset.map_eq_image]
  rfl

/-- The sibling-set partition of the trivial forest is the all-singleton partition. -/
private theorem siblingPartition_singletons (n : ℕ) :
    siblingPartition n ((Finset.range n).image fun x => {x}) = ⟨n, ⊥⟩ := by
  have hF := isPhylogeneticForest_singletons n
  have htriv : ∀ C ∈ (Finset.range n).image (fun x => ({x} : Finset ℕ)), C.card ≤ 1 := by
    intro C hC
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    simp
  have hord := labellingOrder_eq (isLabellingOrder_nil (n := n) htriv)
  refine sigma_eq_iff.mpr ⟨?_, ?_⟩
  · rw [siblingPartition_fst hF, hord]
    simp
  · rw [siblingPartition_parts hF, hord]
    change _ = (⊥ : Finpartition (Finset.range n)).parts
    rw [parts_bot_eq, siblingBlocks_eq_blocksOf hF (isLabellingOrder_nil htriv)]
    ext B
    simp [blocksOf, blockList]

private theorem eq_bot_of_card_le_one {t : ℕ} (π : Finpartition (Finset.range t))
    (h : ∀ B ∈ π.parts, B.card ≤ 1) : π = ⊥ := by
  have hone : ∀ B ∈ π.parts, B.card = 1 := fun B hB =>
    le_antisymm (h B hB) (π.nonempty_of_mem_parts hB).card_pos
  rw [Finpartition.eq_bot_iff_card_parts_eq_card, ← π.sum_card_parts, Finset.sum_const_nat hone,
    mul_one]

/-- A partition is determined by its nontrivial blocks and its ground set. -/
private theorem parts_eq_blocksOf {t : ℕ} (π : Finpartition (Finset.range t))
    {L : List (Finset ℕ)} (hmem : ∀ B, B ∈ L ↔ B ∈ π.parts ∧ 1 < B.card)
    (ht : t = n + (L.length - 1)) : π.parts = blocksOf n L := by
  ext B
  rw [mem_blocksOf, ← ht]
  constructor
  · intro hB
    by_cases hcard : 1 < B.card
    · exact Or.inl ((hmem B).mpr ⟨hB, hcard⟩)
    · obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hB
      have hBx : B = {x} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hx, fun y hy => Finset.card_le_one.mp (by omega) y hy x hx⟩
      refine Or.inr ⟨x, Finset.mem_range.mp (π.le hB hx), fun B' hB' hxB' => ?_, hBx⟩
      have hB'p := (hmem B').mp hB'
      have : B' = B := by
        by_contra hne
        exact Finset.disjoint_left.mp (π.disjoint hB'p.1 hB hne) hxB' hx
      rw [this] at hB'p
      exact hcard hB'p.2
  · rintro (hB | ⟨x, hx, hnot, rfl⟩)
    · exact ((hmem B).mp hB).1
    · obtain ⟨B, hB, hxB⟩ := π.exists_mem (Finset.mem_range.mpr hx)
      by_cases hcard : 1 < B.card
      · exact absurd hxB (hnot B ((hmem B).mpr ⟨hB, hcard⟩))
      · have : B = {x} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hxB, fun y hy => Finset.card_le_one.mp (by omega) y hy x hxB⟩
        rwa [← this]

/-- Every partition with at least one nontrivial block, with the right size, is the sibling-set
partition of the forest of its greedy block order. -/
private theorem exists_forest_of_partition {t : ℕ} (π : Finpartition (Finset.range t))
    (hpos : 0 < (π.parts.filter fun B => 1 < B.card).card)
    (ht : t - (π.parts.filter fun B => 1 < B.card).card + 1 = n) :
    ∃ L : List (Finset ℕ), ValidBlocks n L ∧ IsGreedyOrder n L ∧ L ≠ [] ∧
      (∀ B, B ∈ L ↔ B ∈ π.parts ∧ 1 < B.card) ∧ t = n + (L.length - 1) ∧
      siblingPartition n (recon n L) = ⟨t, π⟩ := by
  set P := π.parts.filter fun B => 1 < B.card with hP
  have hPt : P.card ≤ t := by
    have h1 : P.card ≤ π.parts.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := π.card_parts_le_card
    simp only [Finset.card_range] at h2
    omega
  obtain ⟨L, hnd, hmem, hG⟩ := exists_isGreedyOrder_aux P.card n P rfl
    (fun B hB => π.nonempty_of_mem_parts (Finset.mem_filter.mp hB).1)
    (π.disjoint.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    (fun B hB => by
      have := π.le (Finset.mem_filter.mp hB).1
      rwa [show n + P.card - 1 = t by omega])
  have hmem' : ∀ B, B ∈ L ↔ B ∈ π.parts ∧ 1 < B.card := fun B => by
    rw [hmem, hP, Finset.mem_filter]
  have hlen : L.length = P.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext B
    rw [List.mem_toFinset, hmem]
  have hV : ValidBlocks n L := by
    refine ⟨fun k hk => (hG k hk).1, fun j k hj hk hjk => ?_, fun k hk => ?_⟩
    · have hj' := (hmem' _).mp (List.getElem_mem hj)
      have hk' := (hmem' _).mp (List.getElem_mem hk)
      exact π.disjoint hj'.1 hk'.1 fun h => hjk ((List.Nodup.getElem_inj_iff hnd).mp h)
    · have := ((hmem' _).mp (List.getElem_mem hk)).2
      omega
  have hne : L ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  refine ⟨L, hV, hG, hne, hmem', by omega, ?_⟩
  have hF := hV.isPhylogeneticForest
  have hord := labellingOrder_eq (hV.isLabellingOrder_reconOrder hG)
  have hbl : blockList n (recon n L) (reconOrder n L) = L := hV.map_reconOrder
  refine sigma_eq_iff.mpr ⟨?_, ?_⟩
  · rw [siblingPartition_fst hF, hord, length_reconOrder]
    change _ = t
    omega
  · rw [siblingPartition_parts hF, hord,
      siblingBlocks_eq_blocksOf hF (hV.isLabellingOrder_reconOrder hG), hbl]
    change _ = π.parts
    rw [parts_eq_blocksOf (n := n) π hmem' (by omega)]

private theorem forestPartition_of_trivial (htriv : ∀ C ∈ H, C.card ≤ 1) :
    forestPartition n H = ⟨n - 1, ⊥⟩ := by
  unfold forestPartition
  exact ite_eq_left htriv

private theorem forestPartition_of_nontrivial (hnt : ¬∀ C ∈ H, C.card ≤ 1) :
    forestPartition n H = siblingPartition n H := by
  unfold forestPartition
  exact ite_eq_right hnt

private theorem filter_parts_bot (t : ℕ) :
    ((⊥ : Finpartition (Finset.range t)).parts.filter fun B => 1 < B.card) = ∅ := by
  rw [parts_bot_eq, Finset.filter_eq_empty_iff]
  intro B hB
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hB
  simp

private theorem ValidBlocks.recon_nontrivial {L : List (Finset ℕ)} (hV : ValidBlocks n L)
    (hne : L ≠ []) : ¬∀ C ∈ recon n L, C.card ≤ 1 := by
  intro h
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  have := h (cl n L n) (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)
  have := hV.one_lt_card_cl (x := n) (by omega) le_rfl
  omega

/-- The nontrivial blocks of the sibling-set partition of a nontrivial forest. -/
private theorem card_filter_siblingPartition (hF : IsPhylogeneticForest (Finset.range n) H) :
    ((siblingPartition n H).2.parts.filter fun B => 1 < B.card).card =
      (labellingOrder n H).length := by
  obtain ⟨hV, -, -, hlen, -, hparts⟩ := forest_data hF
  rw [hparts, hV.card_filter_blocksOf, hlen]

private theorem forestPartition_mapsTo (hn : 1 ≤ n)
    (hF : IsPhylogeneticForest (Finset.range n) H) :
    (forestPartition n H).1 - ((forestPartition n H).2.parts.filter fun B => 1 < B.card).card + 1
      = n := by
  by_cases htriv : ∀ C ∈ H, C.card ≤ 1
  · rw [forestPartition_of_trivial htriv]
    simp only [filter_parts_bot, Finset.card_empty]
    omega
  · rw [forestPartition_of_nontrivial htriv, card_filter_siblingPartition hF,
      siblingPartition_fst hF]
    have := List.length_pos_of_ne_nil (labellingOrder_ne_nil hF htriv)
    omega

private theorem forestPartition_injOn :
    Set.InjOn (forestPartition n) {H | IsPhylogeneticForest (Finset.range n) H} := by
  intro H₁ hF₁ H₂ hF₂ heq
  have hcount := congrArg (fun p : (t : ℕ) × Finpartition (Finset.range t) =>
    (p.2.parts.filter fun B => 1 < B.card).card) heq
  by_cases h₁ : ∀ C ∈ H₁, C.card ≤ 1 <;> by_cases h₂ : ∀ C ∈ H₂, C.card ≤ 1
  · rw [eq_singletons_of_trivial hF₁ h₁, eq_singletons_of_trivial hF₂ h₂]
  · exfalso
    rw [forestPartition_of_trivial h₁, forestPartition_of_nontrivial h₂] at hcount
    simp only [filter_parts_bot, Finset.card_empty, card_filter_siblingPartition hF₂] at hcount
    exact labellingOrder_ne_nil hF₂ h₂ (List.length_eq_zero_iff.mp hcount.symm)
  · exfalso
    rw [forestPartition_of_trivial h₂, forestPartition_of_nontrivial h₁] at hcount
    simp only [filter_parts_bot, Finset.card_empty, card_filter_siblingPartition hF₁] at hcount
    exact labellingOrder_ne_nil hF₁ h₁ (List.length_eq_zero_iff.mp hcount)
  · rw [forestPartition_of_nontrivial h₁, forestPartition_of_nontrivial h₂] at heq
    obtain ⟨hV₁, hG₁, hrec₁, -, -, hparts₁⟩ := forest_data hF₁
    obtain ⟨hV₂, hG₂, hrec₂, -, -, hparts₂⟩ := forest_data hF₂
    have hp := congrArg (fun p : (t : ℕ) × Finpartition (Finset.range t) => p.2.parts) heq
    simp only [hparts₁, hparts₂] at hp
    have hf := congrArg (fun P : Finset (Finset ℕ) => P.filter fun B => 1 < B.card) hp
    simp only [hV₁.filter_blocksOf, hV₂.filter_blocksOf] at hf
    have hL := hG₁.eq_of_mem_iff hG₂ hV₁.nodup hV₂.nodup fun B => by
      rw [← List.mem_toFinset, hf, List.mem_toFinset]
    rw [← hrec₁, ← hrec₂, hL]

private theorem forestPartition_surjOn (hn : 1 ≤ n) :
    Set.SurjOn (forestPartition n) {H | IsPhylogeneticForest (Finset.range n) H}
      {p | p.1 - (p.2.parts.filter fun B => 1 < B.card).card + 1 = n} := by
  rintro ⟨t, π⟩ hp
  replace hp : t - (π.parts.filter fun B => 1 < B.card).card + 1 = n := hp
  by_cases hpos : 0 < (π.parts.filter fun B => 1 < B.card).card
  · obtain ⟨L, hV, -, hne, -, -, heq⟩ := exists_forest_of_partition π hpos hp
    refine ⟨recon n L, hV.isPhylogeneticForest, ?_⟩
    rw [forestPartition_of_nontrivial (hV.recon_nontrivial hne), heq]
  · have hzero : (π.parts.filter fun B => 1 < B.card).card = 0 := by omega
    have hall : ∀ B ∈ π.parts, B.card ≤ 1 := by
      intro B hB
      by_contra h
      have : B ∈ π.parts.filter fun B => 1 < B.card := Finset.mem_filter.mpr ⟨hB, by omega⟩
      rw [Finset.card_eq_zero.mp hzero] at this
      simp at this
    refine ⟨(Finset.range n).image fun x => {x}, isPhylogeneticForest_singletons n, ?_⟩
    have htriv : ∀ C ∈ (Finset.range n).image (fun x => ({x} : Finset ℕ)), C.card ≤ 1 := by
      intro C hC
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
      simp
    rw [forestPartition_of_trivial htriv, hzero] at *
    rw [eq_bot_of_card_le_one π hall]
    obtain rfl : t = n - 1 := by omega
    rfl

private theorem forestPartition_bijOn (hn : 1 ≤ n) :
    Set.BijOn (forestPartition n) {H | IsPhylogeneticForest (Finset.range n) H}
      {p | p.1 - (p.2.parts.filter fun B => 1 < B.card).card + 1 = n} :=
  ⟨fun _ hF => forestPartition_mapsTo hn hF, forestPartition_injOn,
    forestPartition_surjOn hn⟩

/-! ### Trees -/

private theorem isPhylogeneticForest_of_isHierarchy {S : Finset ℕ} {H : Finset (Finset ℕ)}
    (h : IsHierarchy S H) : IsPhylogeneticForest S H :=
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

private theorem nontrivial_of_isHierarchy (hn : 2 ≤ n) (h : IsHierarchy (Finset.range n) H) :
    ¬∀ C ∈ H, C.card ≤ 1 := fun hall => by
  have := hall _ h.1
  simp at this
  omega

private theorem ValidBlocks.last_notMem {L : List (Finset ℕ)} (hV : ValidBlocks n L) :
    ∀ B ∈ L, n + (L.length - 1) ∉ B := by
  intro B hB hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
  have := Finset.mem_range.mp (hV.sub k hk hx)
  omega

/-- The forest of a block list is a tree exactly when no number below `n + (|L| - 1)` is left out
of the blocks. -/
private theorem ValidBlocks.isHierarchy_recon_iff {L : List (Finset ℕ)} (hV : ValidBlocks n L)
    (hne : L ≠ []) :
    IsHierarchy (Finset.range n) (recon n L) ↔ ∀ x < n + (L.length - 1), ∃ B ∈ L, x ∈ B := by
  have hlen := List.length_pos_of_ne_nil hne
  have hF := hV.isPhylogeneticForest
  have hlast : (∀ E ∈ recon n L, ¬cl n L (n + (L.length - 1)) ⊂ E) :=
    (hV.maximal_iff (by omega)).mpr hV.last_notMem
  constructor
  · intro hH x hx
    by_contra hnot
    push Not at hnot
    have hmx := (hV.maximal_iff (by omega)).mpr hnot
    have root : ∀ y < n + L.length, (∀ E ∈ recon n L, ¬cl n L y ⊂ E) →
        cl n L y = Finset.range n := by
      intro y hy hmax
      have hsub : cl n L y ⊆ Finset.range n :=
        (hF.1 _ (Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr hy, rfl⟩)).2
      by_contra hne'
      exact hmax _ hH.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩)
    have h1 := root x (by omega) hmx
    have h2 := root (n + (L.length - 1)) (by omega) hlast
    have := hV.cl_injOn (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (h1.trans h2.symm)
    omega
  · intro hall
    have heq : cl n L (n + (L.length - 1)) = Finset.range n := by
      apply Finset.Subset.antisymm (fun i hi => Finset.mem_range.mpr (mem_cl.mp hi).1)
      intro i hi
      -- a maximal cluster above the leaf `{i}`
      obtain ⟨R, hiR, hmax⟩ := (recon n L).exists_le_maximal (hF.2.1 i hi)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmax.1
      have hy' := Finset.mem_range.mp hy
      have hnot := (hV.maximal_iff hy').mp fun E hE hRE => hRE.not_subset (hmax.2 hE hRE.subset)
      replace hiR : i ∈ cl n L y := Finset.singleton_subset_iff.mp hiR
      have hyeq : y = n + (L.length - 1) := by
        by_contra hne'
        obtain ⟨B, hB, hyB⟩ := hall y (by omega)
        exact hnot B hB hyB
      rwa [hyeq] at hiR
    refine ⟨?_, hF.1, hF.2.1, hF.2.2⟩
    rw [← heq]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega), rfl⟩

/-- For a tree, the sibling-set partition has no singleton blocks. -/
private theorem hierarchy_data (hn : 2 ≤ n) (hH : IsHierarchy (Finset.range n) H) :
    (siblingPartition n H).2.parts = (blockList n H (labellingOrder n H)).toFinset ∧
      (∀ B ∈ (siblingPartition n H).2.parts, 2 ≤ B.card) ∧
      (siblingPartition n H).2.parts.card = (labellingOrder n H).length ∧
      (siblingPartition n H).1 = n + ((labellingOrder n H).length - 1) ∧
      labellingOrder n H ≠ [] := by
  have hF := isPhylogeneticForest_of_isHierarchy hH
  obtain ⟨hV, -, hrec, hlen, hfst, hparts⟩ := forest_data hF
  have hne := labellingOrder_ne_nil hF (nontrivial_of_isHierarchy hn hH)
  have hLne : blockList n H (labellingOrder n H) ≠ [] := fun h =>
    hne (List.length_eq_zero_iff.mp (by rw [← hlen, h]; rfl))
  have hH' : IsHierarchy (Finset.range n) (recon n (blockList n H (labellingOrder n H))) := by
    rw [hrec]
    exact hH
  have hall := (hV.isHierarchy_recon_iff hLne).mp hH'
  have hparts' :
      (siblingPartition n H).2.parts = (blockList n H (labellingOrder n H)).toFinset := by
    rw [hparts]
    ext B
    rw [mem_blocksOf, List.mem_toFinset]
    constructor
    · rintro (h | ⟨x, hx, hnot, rfl⟩)
      · exact h
      · obtain ⟨B', hB', hxB'⟩ := hall x hx
        exact absurd hxB' (hnot B' hB')
    · exact Or.inl
  refine ⟨hparts', fun B hB => ?_, ?_, hfst, hne⟩
  · rw [hparts', List.mem_toFinset] at hB
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
    exact hV.two_le k hk
  · rw [hparts', List.toFinset_card_of_nodup hV.nodup, hlen]

private theorem length_labellingOrder (hF : IsPhylogeneticForest (Finset.range n) H) :
    (labellingOrder n H).length = (H.filter fun C => 1 < C.card).card := by
  have ho := isLabellingOrder_labellingOrder hF
  rw [← List.toFinset_card_of_nodup ho.1]
  congr 1
  ext C
  rw [List.mem_toFinset, ho.2.1, Finset.mem_filter]

private theorem siblingPartition_bijOn_hierarchy (hn : 2 ≤ n) :
    Set.BijOn (siblingPartition n) {H | IsHierarchy (Finset.range n) H}
      {p | (∀ B ∈ p.2.parts, 2 ≤ B.card) ∧ p.1 - p.2.parts.card + 1 = n} := by
  refine ⟨fun H hH => ?_, fun H₁ h₁ H₂ h₂ heq => ?_, fun p hp => ?_⟩
  · obtain ⟨-, hge, hcard, hfst, hne⟩ := hierarchy_data hn hH
    have := List.length_pos_of_ne_nil hne
    exact ⟨hge, by rw [hcard, hfst]; omega⟩
  · refine forestPartition_injOn (isPhylogeneticForest_of_isHierarchy h₁)
      (isPhylogeneticForest_of_isHierarchy h₂) ?_
    rw [forestPartition_of_nontrivial (nontrivial_of_isHierarchy hn h₁),
      forestPartition_of_nontrivial (nontrivial_of_isHierarchy hn h₂), heq]
  · obtain ⟨t, π⟩ := p
    obtain ⟨hge, hcount⟩ := hp
    simp only at hge hcount
    have hfilter : (π.parts.filter fun B => 1 < B.card) = π.parts :=
      Finset.filter_true_of_mem fun B hB => by have := hge B hB; omega
    have hpos : 0 < π.parts.card := by
      have ht : 0 < t := by omega
      obtain ⟨B, hB, -⟩ := π.exists_mem (Finset.mem_range.mpr ht)
      exact Finset.card_pos.mpr ⟨B, hB⟩
    obtain ⟨L, hV, -, hne, hmem, ht, heq⟩ := exists_forest_of_partition (n := n) π
      (by rwa [hfilter]) (by rwa [hfilter])
    refine ⟨recon n L, (hV.isHierarchy_recon_iff hne).mpr fun x hx => ?_, heq⟩
    obtain ⟨B, hB, hxB⟩ := π.exists_mem (Finset.mem_range.mpr (show x < t by omega))
    exact ⟨B, (hmem B).mpr ⟨hB, by have := hge B hB; omega⟩, hxB⟩

/-- In a tree, the root comes last in the labelling order. -/
private theorem getLast?_labellingOrder (hn : 2 ≤ n) (hH : IsHierarchy (Finset.range n) H) :
    (labellingOrder n H).getLast? = some (Finset.range n) := by
  have hF := isPhylogeneticForest_of_isHierarchy hH
  obtain ⟨hV, hG, hrec, hlen, -, -⟩ := forest_data hF
  set L := blockList n H (labellingOrder n H) with hL
  have hne := labellingOrder_ne_nil hF (nontrivial_of_isHierarchy hn hH)
  have hlenpos : L.length ≠ 0 := by
    rw [hlen]
    exact fun h => hne (List.length_eq_zero_iff.mp h)
  have ho' := hV.isLabellingOrder_reconOrder hG
  rw [hrec] at ho'
  rw [labellingOrder_eq ho', getLast?_reconOrder, ite_eq_right hlenpos]
  congr 1
  have hmax := (hV.maximal_iff (x := n + (L.length - 1)) (by omega)).mpr hV.last_notMem
  rw [hrec] at hmax
  have hmem : cl n L (n + (L.length - 1)) ∈ H := by
    rw [← hrec]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega), rfl⟩
  by_contra hne'
  exact hmax _ hH.1 (Finset.ssubset_iff_subset_ne.mpr ⟨(hF.1 _ hmem).2, hne'⟩)

private theorem sum_card_parts_ge {t : ℕ} (π : Finpartition (Finset.range t))
    (hge : ∀ B ∈ π.parts, 2 ≤ B.card) : 2 * π.parts.card ≤ t := by
  have h := Finset.card_nsmul_le_sum π.parts Finset.card 2 hge
  rw [π.sum_card_parts, Finset.card_range, smul_eq_mul] at h
  omega

private theorem siblingPartition_bijOn_sigma :
    Set.BijOn (fun p : ℕ × Finset (Finset ℕ) => siblingPartition p.1 p.2)
      {p | 2 ≤ p.1 ∧ IsHierarchy (Finset.range p.1) p.2}
      {q | 0 < q.1 ∧ ∀ B ∈ q.2.parts, 2 ≤ B.card} := by
  refine ⟨fun p hp => ?_, fun p₁ hp₁ p₂ hp₂ heq => ?_, fun q hq => ?_⟩
  · obtain ⟨hge, hcount⟩ := (siblingPartition_bijOn_hierarchy hp.1).mapsTo hp.2
    have h2 : 2 ≤ p.1 := hp.1
    exact ⟨show 0 < (siblingPartition p.1 p.2).1 by omega, hge⟩
  · obtain ⟨n₁, H₁⟩ := p₁
    obtain ⟨n₂, H₂⟩ := p₂
    obtain ⟨-, c₁⟩ := (siblingPartition_bijOn_hierarchy hp₁.1).mapsTo hp₁.2
    obtain ⟨-, c₂⟩ := (siblingPartition_bijOn_hierarchy hp₂.1).mapsTo hp₂.2
    have hc := congrArg (fun q : (t : ℕ) × Finpartition (Finset.range t) =>
      q.1 - q.2.parts.card + 1) heq
    simp only at hc c₁ c₂
    have hn : n₁ = n₂ := by omega
    subst hn
    have h12 : H₁ = H₂ := (siblingPartition_bijOn_hierarchy hp₁.1).injOn hp₁.2 hp₂.2 heq
    rw [h12]
  · obtain ⟨t, π⟩ := q
    obtain ⟨ht, hge⟩ := hq
    simp only at ht hge
    have hpos : 0 < π.parts.card := by
      obtain ⟨B, hB, -⟩ := π.exists_mem (Finset.mem_range.mpr ht)
      exact Finset.card_pos.mpr ⟨B, hB⟩
    have hsum := sum_card_parts_ge π hge
    have hn : 2 ≤ t - π.parts.card + 1 := by omega
    obtain ⟨H, hH, heq⟩ := (siblingPartition_bijOn_hierarchy hn).surjOn
      (show (⟨t, π⟩ : (t : ℕ) × Finpartition (Finset.range t)) ∈
        {p | (∀ B ∈ p.2.parts, 2 ≤ B.card) ∧ p.1 - p.2.parts.card + 1 = t - π.parts.card + 1}
        from ⟨hge, rfl⟩)
    exact ⟨⟨t - π.parts.card + 1, H⟩, ⟨hn, hH⟩, heq⟩

/-- Partitions of a fixed set `{0, …, k - 1}` with a property of their blocks, counted inside
the sigma type of partitions of all such sets. -/
private theorem card_fiber (k : ℕ) (Q : Finset (Finset ℕ) → Prop) :
    Nat.card {π : Finpartition (Finset.range k) // Q π.parts} =
      Nat.card ({p : (t : ℕ) × Finpartition (Finset.range t) | p.1 = k ∧ Q p.2.parts} :
        Set ((t : ℕ) × Finpartition (Finset.range t))) := by
  refine Nat.card_eq_of_bijective (fun π => ⟨⟨k, π.1⟩, rfl, π.2⟩) ⟨fun π₁ π₂ h => ?_, fun p => ?_⟩
  · have h1 := congrArg (fun x : ({p : (t : ℕ) × Finpartition (Finset.range t) |
      p.1 = k ∧ Q p.2.parts} : Set ((t : ℕ) × Finpartition (Finset.range t))) => x.1) h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h1
    exact Subtype.ext h1
  · obtain ⟨⟨t, π⟩, ht, hQ⟩ := p
    simp only at ht
    subst ht
    exact ⟨⟨π, hQ⟩, rfl⟩

private theorem card_hierarchy_eq (hn : 2 ≤ n) (m : ℕ) :
    Nat.card {H : Finset (Finset ℕ) //
        IsHierarchy (Finset.range n) H ∧ (H.filter fun C => 1 < C.card).card = m + 1} =
      Nat.card {π : Finpartition (Finset.range (n + m)) //
        (∀ B ∈ π.parts, 2 ≤ B.card) ∧ π.parts.card = m + 1} := by
  rw [card_fiber (n + m) fun P => (∀ B ∈ P, 2 ≤ B.card) ∧ P.card = m + 1]
  have hbij : Set.BijOn (siblingPartition n)
      {H | IsHierarchy (Finset.range n) H ∧ (H.filter fun C => 1 < C.card).card = m + 1}
      {p | p.1 = n + m ∧ (∀ B ∈ p.2.parts, 2 ≤ B.card) ∧ p.2.parts.card = m + 1} := by
    refine ⟨fun H hH => ?_, fun H₁ h₁ H₂ h₂ heq =>
      (siblingPartition_bijOn_hierarchy hn).injOn h₁.1 h₂.1 heq, fun p hp => ?_⟩
    · obtain ⟨-, hge, hcard, hfst, -⟩ := hierarchy_data hn hH.1
      have hlen := length_labellingOrder (isPhylogeneticForest_of_isHierarchy hH.1)
      refine ⟨?_, hge, ?_⟩
      · rw [hfst, hlen, hH.2]
        omega
      · rw [hcard, hlen, hH.2]
    · obtain ⟨ht, hge, hcard⟩ := hp
      obtain ⟨H, hH, heq⟩ := (siblingPartition_bijOn_hierarchy hn).surjOn
        (show p ∈ {p | (∀ B ∈ p.2.parts, 2 ≤ B.card) ∧ p.1 - p.2.parts.card + 1 = n} from
          ⟨hge, by omega⟩)
      refine ⟨H, ⟨hH, ?_⟩, heq⟩
      obtain ⟨-, -, hcard', -, -⟩ := hierarchy_data hn hH
      rw [← length_labellingOrder (isPhylogeneticForest_of_isHierarchy hH), ← hcard', heq, hcard]
  exact Nat.card_congr hbij.equiv

/-! ### Binary trees -/

private theorem exists_split_iff {S : Finset ℕ} (hF : IsPhylogeneticForest S H)
    {C : Finset ℕ} (hC : C ∈ H) (hcard : 1 < C.card) :
    (∃ D₁ ∈ H, ∃ D₂ ∈ H, Disjoint D₁ D₂ ∧ D₁ ∪ D₂ = C) ↔ (childClusters H C).card = 2 := by
  constructor
  · rintro ⟨D₁, hD₁, D₂, hD₂, hd, hu⟩
    have hne₁ := (hF.1 D₁ hD₁).1
    have hne₂ := (hF.1 D₂ hD₂).1
    have child : ∀ {A B : Finset ℕ}, A ∈ H → B ∈ H → A.Nonempty → B.Nonempty → Disjoint A B →
        A ∪ B = C → A ∈ childClusters H C := by
      intro A B hA hB hAne hBne hAB hABC
      refine mem_childClusters.mpr ⟨hA, Finset.ssubset_iff_subset_ne.mpr
        ⟨hABC ▸ Finset.subset_union_left, fun hAC => ?_⟩, fun E hE hAE hEC => ?_⟩
      · obtain ⟨b, hb⟩ := hBne
        have hbA : b ∈ A := hAC ▸ (hABC ▸ Finset.mem_union_right A hb)
        exact Finset.disjoint_left.mp hAB hbA hb
      · obtain ⟨y, hyE, hyA⟩ := Finset.exists_of_ssubset hAE
        have hyB : y ∈ B := by
          have := hEC.subset hyE
          rw [← hABC, Finset.mem_union] at this
          exact this.resolve_left hyA
        rcases hF.nested hE hB hyE hyB with h | h
        · obtain ⟨a, ha⟩ := hAne
          exact Finset.disjoint_left.mp hAB ha (h (hAE.subset ha))
        · have hCE : C ⊆ E := hABC ▸ Finset.union_subset hAE.subset h
          exact absurd (hEC.trans_subset hCE) (ssubset_irrefl _)
    have h₁ := child hD₁ hD₂ hne₁ hne₂ hd hu
    have h₂ := child hD₂ hD₁ hne₂ hne₁ hd.symm (by rw [Finset.union_comm]; exact hu)
    have hne : D₁ ≠ D₂ := by
      rintro rfl
      obtain ⟨a, ha⟩ := hne₁
      exact Finset.disjoint_left.mp hd ha ha
    have heq : childClusters H C = {D₁, D₂} := by
      ext D
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hD
        obtain ⟨x, hx⟩ := (hF.1 D (mem_childClusters.mp hD).1).1
        have hxC := (mem_childClusters.mp hD).2.1.subset hx
        rw [← hu, Finset.mem_union] at hxC
        rcases hxC with hx₁ | hx₂
        · by_contra hne'
          push Not at hne'
          exact Finset.disjoint_left.mp (hF.disjoint_of_mem_childClusters hD h₁ hne'.1) hx hx₁
        · by_contra hne'
          push Not at hne'
          exact Finset.disjoint_left.mp (hF.disjoint_of_mem_childClusters hD h₂ hne'.2) hx hx₂
      · rintro (rfl | rfl)
        · exact h₁
        · exact h₂
    rw [heq, Finset.card_pair hne]
  · intro h2
    obtain ⟨D₁, D₂, hne, heq⟩ := Finset.card_eq_two.mp h2
    have h₁ : D₁ ∈ childClusters H C := by rw [heq]; simp
    have h₂ : D₂ ∈ childClusters H C := by rw [heq]; simp
    refine ⟨D₁, (mem_childClusters.mp h₁).1, D₂, (mem_childClusters.mp h₂).1,
      hF.disjoint_of_mem_childClusters h₁ h₂ hne, ?_⟩
    have := hF.biUnion_childClusters hC hcard
    rw [heq, Finset.biUnion_insert, Finset.singleton_biUnion] at this
    exact this

private theorem isBinaryHierarchy_iff {S : Finset ℕ} :
    IsBinaryHierarchy S H ↔
      IsHierarchy S H ∧ ∀ C ∈ H, 1 < C.card → (childClusters H C).card = 2 := by
  constructor
  · intro h
    have hH : IsHierarchy S H := Splits.IsBinaryHierarchy.isHierarchy h
    refine ⟨hH, fun C hC hcard => ?_⟩
    exact (exists_split_iff (isPhylogeneticForest_of_isHierarchy hH) hC hcard).mp
      (h.2.2.2.2 C hC hcard)
  · rintro ⟨hH, h2⟩
    exact ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2, fun C hC hcard =>
      (exists_split_iff (isPhylogeneticForest_of_isHierarchy hH) hC hcard).mpr (h2 C hC hcard)⟩

private theorem card_getElem_blockList (hF : IsPhylogeneticForest (Finset.range n) H)
    {ord : List (Finset ℕ)} (ho : IsLabellingOrder n H ord) {k : ℕ}
    (hk : k < (blockList n H ord).length) :
    ((blockList n H ord)[k]).card =
      (childClusters H (ord[k]'(by simpa [length_blockList] using hk))).card := by
  rw [getElem_blockList, Finset.card_image_of_injOn]
  exact (vertexLabel_injOn hF ho).mono fun D hD => (mem_childClusters.mp hD).1

/-- For a tree: all sibling sets have two elements exactly when the tree is binary. -/
private theorem isBinaryHierarchy_iff_card_parts (hn : 2 ≤ n)
    (hH : IsHierarchy (Finset.range n) H) :
    IsBinaryHierarchy (Finset.range n) H ↔ ∀ B ∈ (siblingPartition n H).2.parts, B.card = 2 := by
  have hF := isPhylogeneticForest_of_isHierarchy hH
  have ho := isLabellingOrder_labellingOrder hF
  obtain ⟨hparts, -, -, -, -⟩ := hierarchy_data hn hH
  rw [isBinaryHierarchy_iff, hparts]
  constructor
  · rintro ⟨-, h2⟩ B hB
    rw [List.mem_toFinset] at hB
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
    rw [card_getElem_blockList hF ho hk]
    have hk' : k < (labellingOrder n H).length := by simpa [length_blockList] using hk
    have := (ho.2.1 _).mp (List.getElem_mem hk')
    exact h2 _ this.1 this.2
  · intro h2
    refine ⟨hH, fun C hC hcard => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((ho.2.1 C).mpr ⟨hC, hcard⟩)
    have hkL : k < (blockList n H (labellingOrder n H)).length := by rwa [length_blockList]
    rw [← card_getElem_blockList hF ho hkL]
    exact h2 _ (List.mem_toFinset.mpr (List.getElem_mem hkL))

private theorem siblingPartition_bijOn_binary (hn : 2 ≤ n) :
    Set.BijOn (siblingPartition n) {H | IsBinaryHierarchy (Finset.range n) H}
      {p | p.1 = 2 * n - 2 ∧ ∀ B ∈ p.2.parts, B.card = 2} := by
  refine ⟨fun H hH => ?_, fun H₁ h₁ H₂ h₂ heq =>
    (siblingPartition_bijOn_hierarchy hn).injOn (Splits.IsBinaryHierarchy.isHierarchy h₁)
      (Splits.IsBinaryHierarchy.isHierarchy h₂) heq,
    fun p hp => ?_⟩
  · have hH' : IsHierarchy (Finset.range n) H := Splits.IsBinaryHierarchy.isHierarchy hH
    have h2 := (isBinaryHierarchy_iff_card_parts hn hH').mp hH
    obtain ⟨-, hcount⟩ := (siblingPartition_bijOn_hierarchy hn).mapsTo hH'
    have hsum := (siblingPartition n H).2.sum_card_parts
    rw [Finset.sum_const_nat h2, Finset.card_range] at hsum
    exact ⟨by omega, h2⟩
  · obtain ⟨ht, h2⟩ := hp
    have hsum := p.2.sum_card_parts
    rw [Finset.sum_const_nat h2, Finset.card_range] at hsum
    obtain ⟨H, hH, heq⟩ := (siblingPartition_bijOn_hierarchy hn).surjOn
      (show p ∈ {p | (∀ B ∈ p.2.parts, 2 ≤ B.card) ∧ p.1 - p.2.parts.card + 1 = n} from
        ⟨fun B hB => (h2 B hB).ge, by omega⟩)
    refine ⟨H, (isBinaryHierarchy_iff_card_parts hn hH).mpr ?_, heq⟩
    rw [heq]
    exact h2

private theorem card_binary (hn : 2 ≤ n) :
    Nat.card {H : Finset (Finset ℕ) // IsBinaryHierarchy (Finset.range n) H} = (2 * n - 3)‼ ∧
      Nat.card {π : Finpartition (Finset.range (2 * n - 2)) // ∀ B ∈ π.parts, B.card = 2} =
        (2 * n - 3)‼ := by
  have h1 : Nat.card {H : Finset (Finset ℕ) // IsBinaryHierarchy (Finset.range n) H} =
      (2 * n - 3)‼ := by
    rw [MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.nat_card_binaryHierarchy
      (Finset.range n) (by simp; omega), Finset.card_range]
  refine ⟨h1, ?_⟩
  rw [← h1, card_fiber (2 * n - 2) fun P => ∀ B ∈ P, B.card = 2]
  exact (Nat.card_congr (siblingPartition_bijOn_binary hn).equiv).symm

/-! ### All forests -/

private theorem forestPartition_bijOn_sigma :
    Set.BijOn (fun p : ℕ × Finset (Finset ℕ) => forestPartition p.1 p.2)
      {p | 1 ≤ p.1 ∧ IsPhylogeneticForest (Finset.range p.1) p.2} Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, fun p₁ hp₁ p₂ hp₂ heq => ?_, fun q _ => ?_⟩
  · obtain ⟨n₁, H₁⟩ := p₁
    obtain ⟨n₂, H₂⟩ := p₂
    have c₁ := forestPartition_mapsTo hp₁.1 hp₁.2
    have c₂ := forestPartition_mapsTo hp₂.1 hp₂.2
    have hc := congrArg (fun q : (t : ℕ) × Finpartition (Finset.range t) =>
      q.1 - (q.2.parts.filter fun B => 1 < B.card).card + 1) heq
    simp only at hc c₁ c₂
    have hn : n₁ = n₂ := by omega
    subst hn
    have h12 : H₁ = H₂ := forestPartition_injOn hp₁.2 hp₂.2 heq
    rw [h12]
  · obtain ⟨t, π⟩ := q
    have hn : 1 ≤ t - (π.parts.filter fun B => 1 < B.card).card + 1 := by omega
    obtain ⟨H, hH, heq⟩ := (forestPartition_bijOn hn).surjOn
      (show (⟨t, π⟩ : (t : ℕ) × Finpartition (Finset.range t)) ∈
        {p | p.1 - (p.2.parts.filter fun B => 1 < B.card).card + 1 =
          t - (π.parts.filter fun B => 1 < B.card).card + 1} from rfl)
    exact ⟨⟨_, H⟩, ⟨hn, hH⟩, heq⟩

end Main

/-! ### The correspondence -/

/-- **Sibling-set partitions of rooted phylogenetic trees and forests.**
Label the leaves of rooted phylogenetic trees and forests by $0, \dots, n - 1$ (standing for
$1, \dots, n$) and record a tree or forest by its clusters: a tree on $\{0, \dots, n - 1\}$ is a
hierarchy on $\{0, \dots, n - 1\}$ (a family of nonempty subsets containing the whole set and
every singleton, any two nested or disjoint), a binary tree is a binary hierarchy (every member
with at least two elements the disjoint union of two members), and a forest is a family of
nonempty subsets containing every singleton, any two nested or disjoint. The internal vertices
are the members with at least two elements. Label the internal vertices by the Erdős–Székely and
Diaconis–Holmes rule: one at a time, among the unlabelled internal vertices whose children are
all labelled, the one with the lowest labelled child gets the next label $n, n + 1, \dots$, and
the last internal vertex stays unlabelled. The sibling-set partition $\pi(T)$ of a tree or forest
$T$ with $\ell \ge 1$ internal vertices is the set partition of $\{0, \dots, t - 1\}$,
$t = n + \ell - 1$, whose blocks are the sets of labels of the children of each internal vertex
together with, for a forest, the singleton of the label of each root other than the unlabelled
vertex; for $\ell = 0$ it is the all-singleton partition of $\{0, \dots, n - 1\}$. For a set
partition $\pi$ of $\{0, \dots, t - 1\}$ write $\ell(\pi)$ for its number of blocks and
$\ell_{\ge 2}(\pi)$ for its number of blocks with at least two elements (the empty partition of
the empty set, $t = 0$, is allowed). Then:

1. every forest on $\{0, \dots, n - 1\}$ has exactly one such labelling, and in a tree on
   $n \ge 2$ leaves the vertex left unlabelled is the root;
2. for $n \ge 2$, $T \mapsto \pi(T)$ is a bijection from the trees on $\{0, \dots, n - 1\}$ onto
   the set partitions $\pi$ of sets $\{0, \dots, t - 1\}$ into blocks of size at least $2$ with
   $n = t - \ell(\pi) + 1$, and $\ell(\pi(T))$ is the number of internal vertices of $T$, of
   which $m = \ell(\pi(T)) - 1$ are not the root;
3. over all $n$, $(n, T) \mapsto \pi(T)$ is a bijection from the trees with $n \ge 2$ leaves onto
   the set partitions of sets $\{0, \dots, t - 1\}$ with $t \ge 1$ into blocks of size at
   least $2$;
4. for $n \ge 2$ and every $m$, the trees on $\{0, \dots, n - 1\}$ with $m + 1$ internal vertices
   are as many as the set partitions of $\{0, \dots, n + m - 1\}$ into $m + 1$ blocks of size at
   least $2$;
5. for $n \ge 2$, $T \mapsto \pi(T)$ is a bijection from the binary trees on $\{0, \dots, n - 1\}$
   onto the perfect matchings of $\{0, \dots, 2n - 3\}$ (set partitions of it into blocks of size
   $2$), and both are counted by $(2n - 3)!! = 1 \cdot 3 \cdots (2n - 3)$;
6. for $n \ge 1$, the map sending the trivial forest (every tree a single leaf) to the
   all-singleton partition of $\{0, \dots, n - 2\}$ (the empty partition when $n = 1$) and every
   other forest $T$ to $\pi(T)$ is a bijection from the forests on $\{0, \dots, n - 1\}$ onto the
   set $\Lambda_{[n]}$ of set partitions $\pi$ of sets $\{0, \dots, t - 1\}$, $t \ge 0$, with
   $t - \ell_{\ge 2}(\pi) + 1 = n$; the sibling-set partition of the trivial forest on $n$ leaves
   is the all-singleton partition of $\{0, \dots, n - 1\}$, which lies in $\Lambda_{[n + 1]}$;
7. this map, over all $n \ge 1$, is a bijection from all forests onto all set partitions of the
   sets $\{0, \dots, t - 1\}$, $t \ge 0$.

Source: [A. Francis and P. D. Jarvis, *Brauer and partition diagram models for phylogenetic
trees and forests* (Algorithm 1, p. 3, applied to trees that are not binary in Section 6.1,
p. 14, and to forests in the proof of Theorem 6.5, p. 18; Section 2, pp. 2–3; Lemma 6.1, p. 14;
Theorem 6.3, Corollary 6.4 and the remark after it, p. 16)][francis2022brauer]. The forest
clauses 6 and 7 are derived here; the source's forest theorem (Theorem 6.5, p. 18) is stated
there for partitions of nonempty sets, with the trivial forest on $n$ leaves paired with the
all-singleton partition of an $n$-element set. -/
theorem siblingPartition_bijOn_setPartitions :
    (∀ (n : ℕ) (H : Finset (Finset ℕ)), IsPhylogeneticForest (Finset.range n) H →
        ∃! ord, IsLabellingOrder n H ord) ∧
    (∀ (n : ℕ) (H : Finset (Finset ℕ)), 2 ≤ n → IsHierarchy (Finset.range n) H →
        (labellingOrder n H).getLast? = some (Finset.range n)) ∧
    (∀ n : ℕ, 2 ≤ n → Set.BijOn (siblingPartition n) {H | IsHierarchy (Finset.range n) H}
        {p | (∀ B ∈ p.2.parts, 2 ≤ B.card) ∧ p.1 - p.2.parts.card + 1 = n}) ∧
    (∀ (n : ℕ) (H : Finset (Finset ℕ)), 2 ≤ n → IsHierarchy (Finset.range n) H →
        (siblingPartition n H).2.parts.card = (H.filter fun C => 1 < C.card).card) ∧
    Set.BijOn (fun p : ℕ × Finset (Finset ℕ) => siblingPartition p.1 p.2)
        {p | 2 ≤ p.1 ∧ IsHierarchy (Finset.range p.1) p.2}
        {q | 0 < q.1 ∧ ∀ B ∈ q.2.parts, 2 ≤ B.card} ∧
    (∀ n m : ℕ, 2 ≤ n →
        Nat.card {H : Finset (Finset ℕ) //
          IsHierarchy (Finset.range n) H ∧ (H.filter fun C => 1 < C.card).card = m + 1} =
        Nat.card {π : Finpartition (Finset.range (n + m)) //
          (∀ B ∈ π.parts, 2 ≤ B.card) ∧ π.parts.card = m + 1}) ∧
    (∀ n : ℕ, 2 ≤ n → Set.BijOn (siblingPartition n) {H | IsBinaryHierarchy (Finset.range n) H}
        {p | p.1 = 2 * n - 2 ∧ ∀ B ∈ p.2.parts, B.card = 2}) ∧
    (∀ n : ℕ, 2 ≤ n →
        Nat.card {H : Finset (Finset ℕ) // IsBinaryHierarchy (Finset.range n) H} = (2 * n - 3)‼ ∧
        Nat.card {π : Finpartition (Finset.range (2 * n - 2)) // ∀ B ∈ π.parts, B.card = 2} =
          (2 * n - 3)‼) ∧
    (∀ n : ℕ, 1 ≤ n → Set.BijOn (forestPartition n)
        {H | IsPhylogeneticForest (Finset.range n) H}
        {p | p.1 - (p.2.parts.filter fun B => 1 < B.card).card + 1 = n}) ∧
    (∀ n : ℕ, siblingPartition n ((Finset.range n).image fun x => {x}) = ⟨n, ⊥⟩ ∧
        n - ((⊥ : Finpartition (Finset.range n)).parts.filter fun B => 1 < B.card).card + 1 =
          n + 1) ∧
    Set.BijOn (fun p : ℕ × Finset (Finset ℕ) => forestPartition p.1 p.2)
        {p | 1 ≤ p.1 ∧ IsPhylogeneticForest (Finset.range p.1) p.2} Set.univ := by
  refine ⟨fun n H hF => ?_, fun n H hn hH => getLast?_labellingOrder hn hH,
    fun n hn => siblingPartition_bijOn_hierarchy hn, fun n H hn hH => ?_,
    siblingPartition_bijOn_sigma, fun n m hn => card_hierarchy_eq hn m,
    fun n hn => siblingPartition_bijOn_binary hn, fun n hn => card_binary hn,
    fun n hn => forestPartition_bijOn hn, fun n => ⟨siblingPartition_singletons n, ?_⟩,
    forestPartition_bijOn_sigma⟩
  · obtain ⟨ord, ho⟩ := exists_isLabellingOrder hF
    exact ⟨ord, ho, fun ord' ho' => ho'.eq ho⟩
  · obtain ⟨-, -, hcard, -, -⟩ := hierarchy_data hn hH
    rw [hcard, length_labellingOrder (isPhylogeneticForest_of_isHierarchy hH)]
  · rw [filter_parts_bot, Finset.card_empty]
    omega

end Cslib.Bioinformatics.Phylogenetics.SiblingPartition
