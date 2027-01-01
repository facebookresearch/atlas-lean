/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.CherryCoverCharacterization
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cherry picking on rooted phylogenetic networks

A rooted phylogenetic network is a finite set of arcs (`Phylogenetics.CherryCover`): the vertices
are the endpoints of the arcs, and a leaf's name is its taxon. This module adds the notions of
Janssen, Jones and Murakami's cherry-picking approach to network hybridization: networks with
binary tree nodes and reticulations of any in-degree, tree-child networks, the reticulation
number, cherries and reticulated cherries and their reduction, tree-child sequences and their
weight, and the display of one network by another.

## Main definitions

* `IsNetwork ρ G`, `IsTreeChild ρ G`, `reticulationNumber G`.
* `IsCherry G x y`, `IsReticulatedCherry G x y`, `reducePair G x y`, `reduceSeq G S`.
* `IsTreeChildSequence S`, `weight X S`.
* `Displays ρ G H`.

## Main results

* `reticulationNumber_eq_sum`: a reticulation with `j` parents contributes `j - 1`.
* `weight_eq_length_sub_card_firsts`: the weight of a nonempty tree-child sequence, with `X` the
  taxa it involves, counts its pairs whose first entry already occurs earlier.

## Implementation notes

* All networks of a statement share the root name `ρ`; reductions never delete or suppress the
  root.
* Reducing a pair applies `CherryCover.pick` to the arcs into its two leaves. In a network each
  leaf has one incoming arc, so at most one such pair of arcs is a pick.

## References

* [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
  (Section 2: Definitions 1–3 and 5, pp. 2–3; Section 3: Definition 6, p. 4)][janssen2019combining]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.NetworkCherryPicking

open Phylogenetics.CherryCover

variable {V : Type*} [DecidableEq V]

/-- **Vertices of an arc set.** For a finite set $G$ of arcs, `vertices G` is the set of their
endpoints, the vertices of the network $G$.

Source: introduced here. -/
def vertices (G : Finset (V × V)) : Finset V :=
  G.image Prod.fst ∪ G.image Prod.snd

/-- **Leaves.** For a finite set $G$ of arcs, `leaves G` is the set of its vertices that have a
parent and no children; in a network these are the leaves, named by their taxa.

Source: [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
(Section 2, Definition 1, p. 2)][janssen2019combining]. -/
def leaves (G : Finset (V × V)) : Finset V :=
  (G.image Prod.snd).filter fun v => children G v = ∅

/-- **Phylogenetic network.** A finite set $G$ of arcs on $V$ with root $\rho$ is a rooted
phylogenetic network when it has no directed cycle, the root has no parent and one child, and
every other vertex is a leaf (one parent and no children), a tree node (one parent and two
children) or a reticulation (at least two parents and one child). The leaves carry their names as
taxon labels; reticulations may have any number of parents.

Source: [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
(Section 2, Definition 1, p. 2)][janssen2019combining]. -/
def IsNetwork (ρ : V) (G : Finset (V × V)) : Prop :=
  Phylogenetics.CherryCover.IsNetwork ρ G ∧ ∀ v ∈ vertices G, (children G v).card ≤ 2

/-- **Tree-child network.** A network $G$ with root $\rho$ is tree-child when each of its tree
nodes and reticulations has at least one child that is not a reticulation, that is, a child with
exactly one parent.

Source: [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
(Section 2, after Definition 1, p. 2)][janssen2019combining]. -/
def IsTreeChild (ρ : V) (G : Finset (V × V)) : Prop :=
  ∀ v ∈ vertices G, v ≠ ρ → (children G v).Nonempty →
    ∃ c ∈ children G v, (parents G c).card = 1

/-- **Reticulation number.** For a network $G$, the reticulation number $r(G)$ is the number of
reticulation arcs, the arcs into vertices with at least two parents, minus the number of such
vertices, the reticulations.

Source: [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
(Section 2, after Definition 1, p. 2)][janssen2019combining]. -/
def reticulationNumber (G : Finset (V × V)) : ℕ :=
  (G.filter fun e => 2 ≤ (parents G e.2).card).card -
    ((vertices G).filter fun v => 2 ≤ (parents G v).card).card

/-- **Cherry.** Two distinct leaves $x$ and $y$ of a network $G$ form a cherry when they share a
parent.

Source: [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
(Section 2, Definition 2, p. 2)][janssen2019combining]. -/
def IsCherry (G : Finset (V × V)) (x y : V) : Prop :=
  x ≠ y ∧ x ∈ leaves G ∧ y ∈ leaves G ∧ ∃ p ∈ parents G x, (p, y) ∈ G

/-- **Reticulated cherry.** Two distinct leaves of a network $G$ form the reticulated cherry
$(x, y)$ when the parent $p$ of $x$ is a reticulation (it has at least two parents) and the
parent of $y$ is one of the parents of $p$.

Source: [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
(Section 2, Definition 2, p. 2)][janssen2019combining]. -/
def IsReticulatedCherry (G : Finset (V × V)) (x y : V) : Prop :=
  x ≠ y ∧ x ∈ leaves G ∧ y ∈ leaves G ∧
    ∃ p ∈ parents G x, 2 ≤ (parents G p).card ∧ ∃ q ∈ parents G y, (q, p) ∈ G

/-- **Reducing a pair of leaves.** For a network $G$ and leaves $x$, $y$, the network $G(x, y)$
is obtained as follows. If $x$ and $y$ form a cherry, remove $x$ with its arc and suppress its
parent, which is left with one parent and one child: delete it and join its parent to its child.
For a reticulated cherry $(x, y)$, delete the arc from the parent of $y$ to the parent of $x$,
and suppress either of these two vertices if it is left with one parent and one child. Otherwise
$G(x, y) = G$. Formally, the pick of the arcs into $x$ and into $y$ (`CherryCover.pick`) is
applied when they form one (`CherryCover.picks`); the result is the union over such pairs of
arcs, of which a network has at most one, since each of its leaves has one incoming arc.

Source: [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
(Section 2, Definition 3, p. 2)][janssen2019combining]. -/
def reducePair (G : Finset (V × V)) (x y : V) : Finset (V × V) :=
  if (picks G).filter (fun p => p.1.2 = x ∧ p.2.2 = y) = ∅ then G
  else ((picks G).filter fun p => p.1.2 = x ∧ p.2.2 = y).biUnion fun p => pick G p.1 p.2

/-- **Reducing by a sequence.** For a network $G$ and a sequence $S = (x_1, y_1) \cdots (x_n, y_n)$
of ordered pairs of leaves, `reduceSeq G S` is the network
$G S = G(x_1, y_1)(x_2, y_2) \cdots (x_n, y_n)$ obtained by reducing the pairs in order
(`reducePair`). The sequence reduces $G$ to the leaf $x$ when $G S$ is the one-leaf tree on $x$,
the arc set $\{(\rho, x)\}$.

Source: [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
(Section 2, Definition 5 and the paragraph after it, pp. 3–4)][janssen2019combining]. -/
def reduceSeq (G : Finset (V × V)) (S : List (V × V)) : Finset (V × V) :=
  S.foldl (fun H p => reducePair H p.1 p.2) G

/-- **Tree-child sequence.** A sequence $S = (x_1, y_1) \cdots (x_n, y_n)$ of ordered pairs of
distinct taxa is a tree-child sequence when the second entry $y_i$ of each pair occurs as a first
entry $x_j$ of a later pair ($j > i$) or equals the second entry $y_n$ of the last pair, and no
first entry $x_i$ occurs as a second entry $y_j$ of a later pair ($j > i$).

Source: [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
(Section 2, Definition 5, p. 3)][janssen2019combining]. -/
def IsTreeChildSequence (S : List (V × V)) : Prop :=
  (∀ p ∈ S, p.1 ≠ p.2) ∧
    (∀ i : Fin S.length, (∃ j : Fin S.length, i < j ∧ S[j].1 = S[i].2) ∨
      S.getLast?.map Prod.snd = some S[i].2) ∧
    S.Pairwise fun p q => q.2 ≠ p.1

/-- **Weight of a sequence.** For a set $X$ of taxa and a sequence $S$ of ordered pairs of taxa,
the weight of $S$ is $w(S) = |S| - |X| + 1$, computed in the integers.

Source: introduced here, for the weight of a tree-child sequence of [R. Janssen, M. Jones and
Y. Murakami, *Combining networks using cherry picking sequences* (Section 2, after Definition 5,
p. 3)][janssen2019combining], which is defined there with $X$ the set of leaves that the sequence
involves. -/
def weight (X : Finset V) (S : List (V × V)) : ℤ :=
  (S.length : ℤ) - X.card + 1

/-- **A step towards a subnetwork.** For a root $\rho$ and a set $Y$ of taxa, one step from a
finite set $G$ of arcs deletes an arc into a vertex with at least two parents, removes a vertex
without children that is not in $Y$ together with its arcs, or suppresses a vertex other than
$\rho$ with one parent and one child (`CherryCover.suppress`).

Source: introduced here, for the subnetworks of [R. Janssen, M. Jones and Y. Murakami, *Combining
networks using cherry picking sequences* (Section 3, Definition 6, p. 4)][janssen2019combining]. -/
inductive SubnetworkStep (ρ : V) (Y : Finset V) : Finset (V × V) → Finset (V × V) → Prop
  /-- Delete an arc into a vertex with at least two parents. -/
  | deleteReticulationArc {G : Finset (V × V)} {u v : V} (huv : (u, v) ∈ G)
      (hv : 2 ≤ (parents G v).card) : SubnetworkStep ρ Y G (G.erase (u, v))
  /-- Remove a vertex without children, and its arcs, if it is not in `Y`. -/
  | removeLeaf {G : Finset (V × V)} {x : V} (hx : x ∈ G.image Prod.snd)
      (hleaf : children G x = ∅) (hY : x ∉ Y) : SubnetworkStep ρ Y G (G.filter fun e => e.2 ≠ x)
  /-- Suppress a vertex other than the root with one parent and one child. -/
  | suppress {G : Finset (V × V)} {v : V} (hv : v ≠ ρ) (h₁ : (parents G v).card = 1)
      (h₂ : (children G v).card = 1) : SubnetworkStep ρ Y G (Phylogenetics.CherryCover.suppress G v)

/-- **Display.** A network $G$ with root $\rho$ displays a network $H$ on the taxa $Y$ when $H$
arises from a subnetwork of $G$ on $Y$ by contracting arcs. A subnetwork on $Y$ is a network with
leaves $Y$ reached from $G$ by deleting arcs into reticulations, removing vertices without
children that are not in $Y$ (leaves whose taxa lie outside $Y$, and vertices left without
children), and suppressing vertices other than the root with one parent and one child. An arc
$u \to v$ is contracted (`CherryCover.contract`) when $u$ is not the root and $v$ has children.
The vertices of $H$ other than the root and the leaves may carry other names: $H$ is the result
with its vertices renamed by a bijection of $V$ fixing $\rho$ and the leaves.

Source: [R. Janssen, M. Jones and Y. Murakami, *Combining networks using cherry picking sequences*
(Section 3, Definition 6, p. 4)][janssen2019combining]. -/
def Displays (ρ : V) (G H : Finset (V × V)) : Prop :=
  ∃ M M' : Finset (V × V), Relation.ReflTransGen (SubnetworkStep ρ (leaves H)) G M ∧
    IsNetwork ρ M ∧ leaves M = leaves H ∧
    Relation.ReflTransGen (fun A B => ∃ u v, InternalArc ρ A u v ∧ B = contract A u v) M M' ∧
    ∃ e : V ≃ V, e ρ = ρ ∧ (∀ x ∈ leaves M', e x = x) ∧
      M'.map (e.prodCongr e).toEmbedding = H

instance instDecidableIsTreeChild (ρ : V) (G : Finset (V × V)) :
    Decidable (IsTreeChild ρ G) := by
  unfold IsTreeChild; infer_instance

instance instDecidableIsCherry (G : Finset (V × V)) (x y : V) :
    Decidable (IsCherry G x y) := by
  unfold IsCherry; infer_instance

instance instDecidableIsReticulatedCherry (G : Finset (V × V)) (x y : V) :
    Decidable (IsReticulatedCherry G x y) := by
  unfold IsReticulatedCherry; infer_instance

instance instDecidableIsTreeChildSequence (S : List (V × V)) :
    Decidable (IsTreeChildSequence S) := by
  unfold IsTreeChildSequence; infer_instance

/-! ### Reticulation number -/

-- The arcs into `v` correspond to its parents.
private theorem card_filter_snd_eq (G : Finset (V × V)) (v : V) :
    (G.filter fun e => e.2 = v).card = (parents G v).card := by
  rw [parents, Finset.card_image_of_injOn]
  intro e he f hf h
  have he' := (Finset.mem_filter.1 he).2
  have hf' := (Finset.mem_filter.1 hf).2
  exact Prod.ext h (he'.trans hf'.symm)

/-- **Reticulation number as a sum.** For a finite set $G$ of arcs, the reticulation number is
the sum, over the reticulations $v$ (the vertices with at least two parents), of the number of
parents of $v$ minus one:

$$
r(G) = \sum_{v} \bigl(|\mathrm{parents}(v)| - 1\bigr),
$$

so a reticulation with $j$ parents contributes $j - 1$.

Source: derived here. -/
theorem reticulationNumber_eq_sum (G : Finset (V × V)) :
    reticulationNumber G = ∑ v ∈ (vertices G).filter (fun v => 2 ≤ (parents G v).card),
      ((parents G v).card - 1) := by
  set R := (vertices G).filter fun v => 2 ≤ (parents G v).card
  have harcs : (G.filter fun e => 2 ≤ (parents G e.2).card).card =
      ∑ v ∈ R, (parents G v).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := R)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [← card_filter_snd_eq, Finset.filter_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, -, h2⟩
        exact ⟨h, h2⟩
      · rintro ⟨h, h2⟩
        exact ⟨h, h2 ▸ (Finset.mem_filter.1 hv).2, h2⟩
    · intro e he
      obtain ⟨he, h2⟩ := Finset.mem_filter.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), h2⟩
  rw [reticulationNumber, harcs, Finset.card_eq_sum_ones R,
    ← Finset.sum_tsub_distrib _ fun v hv => le_trans (by omega) (Finset.mem_filter.1 hv).2]

/-! ### Weight of tree-child sequences -/

/-- **The weight counts repeated first entries.** For a nonempty tree-child sequence $S$ whose
entries are exactly the taxa of $X$, the weight $w(S) = |S| - |X| + 1$ is the number of pairs of
$S$ minus the number of distinct first entries; in particular it is nonnegative.

Source: derived here. -/
theorem weight_eq_length_sub_card_firsts {S : List (V × V)} (hS : IsTreeChildSequence S)
    (hne : S ≠ []) :
    weight (S.map Prod.fst ++ S.map Prod.snd).toFinset S =
      S.length - (S.map Prod.fst).toFinset.card ∧
    ((S.map Prod.fst).toFinset.card : ℤ) ≤ S.length := by
  obtain ⟨hdist, hsecond, hpair⟩ := hS
  -- Each second entry is a first entry or the second entry of the last pair.
  have hsec : ∀ p ∈ S, p.2 ∈ S.map Prod.fst ∨ S.getLast?.map Prod.snd = some p.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    rcases hsecond ⟨i, hi⟩ with ⟨j, -, hj⟩ | h
    · exact Or.inl (List.mem_map.2 ⟨_, List.getElem_mem _, hj⟩)
    · exact Or.inr h
  clear hsecond
  obtain ⟨T, last, rfl⟩ := (List.eq_nil_or_concat S).resolve_left hne
  simp only [List.concat_eq_append] at *
  set F := ((T ++ [last]).map Prod.fst).toFinset
  -- Every entry is a first entry, except the second entry of the last pair.
  have hlast : last.2 ∉ F := by
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_append, List.mem_singleton]
    rintro ⟨p, hp | hp, hp1⟩
    · exact (List.pairwise_append.1 hpair).2.2 p hp last (List.mem_singleton_self _) hp1.symm
    · subst hp
      exact hdist p (List.mem_append_right _ (List.mem_singleton_self _)) hp1
  have hunion : ((T ++ [last]).map Prod.fst ++ (T ++ [last]).map Prod.snd).toFinset =
      insert last.2 F := by
    ext v
    simp only [List.mem_toFinset, List.mem_append, Finset.mem_insert, F]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        rcases hsec p hp with h | h
        · exact Or.inr h
        · left
          simp at h
          exact h.symm
    · rintro (rfl | h)
      · exact Or.inr (List.mem_map.2 ⟨last, by simp, rfl⟩)
      · exact Or.inl h
  have hF : F.card ≤ (T ++ [last]).length := by
    have := List.toFinset_card_le ((T ++ [last]).map Prod.fst)
    rwa [List.length_map] at this
  refine ⟨?_, by exact_mod_cast hF⟩
  rw [weight, hunion, Finset.card_insert_of_notMem hlast]
  omega

end Domains.Biology.Phylogenetics.NetworkCherryPicking
