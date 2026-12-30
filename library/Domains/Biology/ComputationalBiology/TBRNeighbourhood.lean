/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRDistanceShared
public import Domains.Biology.ComputationalBiology.SharedSplits
public import CSLibExt.Complexity.NPComplete.NNIDistanceDefs
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Operations and neighbours of an unrooted binary phylogenetic tree

An operation records the unordered cut split and the resulting labelled topology.
A neighbour records only the resulting labelled topology. Both exclude the original
labelled topology.

## References

* ATLAS, *Size of the TBR neighbourhood of an unrooted binary tree*, setting and expansion.
* [P. J. Humphries and T. Wu, *On the neighbourhoods of trees*, arXiv (2012)
  (Lemma 3.1, Theorems 3.3, 3.5 and 3.6)][humphries2012neighbourhoods] (not read; unverified).
-/

public section

namespace Biology.Phylogenetics.TBR

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.NNIDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted
open WantedExt.Biology.ComputationalBiology.SharedSplitsWanted

variable {n : ℕ} {T U : UnrootedBinaryTree (Fin n)} {A : Finset (Fin n)}

/-- A non-restoring TBR move from `T` to `U` cutting the split `A | Aᶜ`. The split is
present in both trees, and on each side the restricted trees agree after suppressing
vertices of degree two, as tested by their quartets. -/
def IsTBRAt (T U : UnrootedBinaryTree (Fin n)) (A : Finset (Fin n)) : Prop :=
  A ∈ edgeSplits T ∧ A ∈ edgeSplits U ∧ RestrictionsAgree T U A ∧
    RestrictionsAgree T U Aᶜ ∧ ¬ T.Iso U

/-- Existence of a cut is the usual TBR step with the original topology excluded. -/
theorem exists_isTBRAt_iff : (∃ A, IsTBRAt T U A) ↔ IsTBRStep T U ∧ ¬ T.Iso U := by
  constructor
  · rintro ⟨A, hT, hU, hA, hB, hne⟩
    exact ⟨⟨A, hT, hU, hA, hB⟩, hne⟩
  · rintro ⟨⟨A, hT, hU, hA, hB⟩, hne⟩
    exact ⟨A, hT, hU, hA, hB, hne⟩

/-- Choosing the other side of the cut does not change the TBR move. -/
theorem IsTBRAt.compl (h : IsTBRAt T U A) : IsTBRAt T U Aᶜ := by
  obtain ⟨hT, hU, hA, hB, hne⟩ := h
  exact ⟨compl_mem_edgeSplits hT, compl_mem_edgeSplits hU, hB, by simpa using hA, hne⟩

/-- An SPR move is a non-restoring TBR move retaining the attachment point on at least
one side. On that side, the restricted topologies agree even with any one leaf of the
opposite side adjoined. This includes sides with just one or two leaves. -/
def IsSPRAt (T U : UnrootedBinaryTree (Fin n)) (A : Finset (Fin n)) : Prop :=
  IsTBRAt T U A ∧ ((∀ x ∈ Aᶜ, RestrictionsAgree T U (insert x A)) ∨
    ∀ x ∈ A, RestrictionsAgree T U (insert x Aᶜ))

/-- Moving a single leaf is an SPR when its pendant split is present in both trees,
the remaining leaves have the same restricted topology and the full topologies differ. -/
theorem IsSPRAt.of_singleton {x : Fin n} (hT : {x} ∈ edgeSplits T) (hU : {x} ∈ edgeSplits U)
    (hne : ¬ T.Iso U) (hB : RestrictionsAgree T U {x}ᶜ) : IsSPRAt T U {x} := by
  refine ⟨⟨hT, hU, ?_, hB, hne⟩, Or.inl ?_⟩
  · intro a ha b hb c _ d _ hn
    simp only [Finset.mem_singleton] at ha hb
    exact ((List.nodup_cons.mp hn).1 (by simp [ha, hb])).elim
  · intro y _ a ha b hb c hc d _ hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp at hn

/-- Every SPR at a given cut is also a TBR at that cut. -/
theorem IsSPRAt.isTBRAt (h : IsSPRAt T U A) : IsTBRAt T U A := h.1

/-- SPR also treats the two sides of the cut symmetrically. -/
theorem IsSPRAt.compl (h : IsSPRAt T U A) : IsSPRAt T U Aᶜ := by
  refine ⟨h.1.compl, ?_⟩
  simpa only [compl_compl] using h.2.symm

/-- Let $T$ and $U$ be unrooted binary trees on the same $n$ leaf labels. Let $A$ be a
subset of the labels and $A^c$ its complement. A nearest-neighbour interchange (NNI)
from $T$ to $U$ at the split $A \mid A^c$ means that both of the following hold:

* The move is a subtree prune and regraft (SPR) at this split. Both trees display the
  split but are not isomorphic by a label-preserving map. They display the same quartets
  on each side, and on at least one side they still agree after adjoining any one label
  from the opposite side. Agreement tests every four distinct labels in the set and is
  automatic for fewer than four.
* There exist an internal edge $uv$ of $T$, a neighbour $b \ne v$ of $u$ and a neighbour
  $c \ne u$ of $v$ such that the labels on the $b$ side of $ub$ are either $A$ or $A^c$.
  Replacing $ub$ and $vc$ by $uc$ and $vb$ must give a tree isomorphic to $U$ by a map
  preserving every leaf label. -/
def IsNNIAt (T U : UnrootedBinaryTree (Fin n)) (A : Finset (Fin n)) : Prop :=
  IsSPRAt T U A ∧ ∃ u v b c : T.V, T.G.Adj u v ∧ T.G.degree u ≠ 1 ∧ T.G.degree v ≠ 1 ∧
    T.G.Adj u b ∧ b ≠ v ∧ T.G.Adj v c ∧ c ≠ u ∧
    (edgeSide T u b = A ∨ edgeSide T u b = Aᶜ) ∧
    ∃ φ : nniSwap T.G u v b c ≃g U.G, ∀ x, φ (T.label x) = U.label x

/-- Forgetting the designated cut of an NNI operation gives an NNI step. -/
theorem IsNNIAt.isNNIStep (h : IsNNIAt T U A) : IsNNIStep T U := by
  obtain ⟨_, u, v, b, c, huv, hu, hv, hub, hb, hvc, hc, _, he⟩ := h
  exact ⟨u, v, b, c, huv, hu, hv, hub, hb, hvc, hc, he⟩

/-- Fix a set of $n$ leaf labels. Let $R(U,A)$ be any predicate on an unrooted binary
output tree $U$ on these labels and a subset $A$ of the labels. The operation set of $R$
consists of all pairs $(\{A,A^c\},[U])$ for which $R(U,A)$ holds. The first coordinate
is the unordered pair of $A$ and its complement; the second is the label-preserving
isomorphism class of $U$. The definition alone does not require an edge cut or a change
of topology: even $A = \varnothing$ is allowed if $R$ permits it. -/
def operations (R : UnrootedBinaryTree (Fin n) → Finset (Fin n) → Prop) :
    Set (Sym2 (Finset (Fin n)) × TreeClass n) :=
  {p | ∃ U A, R U A ∧ p = (s(A, Aᶜ), Quot.mk _ U)}

/-- Fix a set of $n$ leaf labels and any predicate $R$ on unrooted binary output trees
on these labels and subsets of the labels. If $R(U,A)$ holds for a tree $U$ and a subset
$A$, then $(\{A,A^c\},[U])$ belongs to the operation set of $R$. Here $\{A,A^c\}$ is the
unordered pair of $A$ and its complement, and $[U]$ is the label-preserving isomorphism
class of $U$. -/
theorem mem_operations {R : UnrootedBinaryTree (Fin n) → Finset (Fin n) → Prop} (h : R U A) :
    (s(A, Aᶜ), Quot.mk _ U) ∈ operations R :=
  ⟨U, A, h, rfl⟩

/-- Fix a nonempty set of $n$ leaf labels and choose a label $a$ in it. Let $R(U,A)$ be
any predicate on an unrooted binary output tree $U$ on these labels and a subset $A$ of
the labels. The set of all pairs $(\{A,A^c\},[U])$ for which $R(U,A)$ holds is finite.
Here $\{A,A^c\}$ is the unordered pair of $A$ and its complement, and $[U]$ is the
label-preserving isomorphism class of $U$. -/
theorem operations_finite (a : Fin n) (R : UnrootedBinaryTree (Fin n) → Finset (Fin n) → Prop) :
    (operations R).Finite := by
  let : Finite (TreeClass n) := Finite.of_injective _ (quotEquivHierarchy a).injective
  exact Set.toFinite _

/-- Fix a set of $n$ leaf labels. Let $R(U,A)$ be any predicate on an unrooted binary
output tree $U$ on these labels and a subset $A$ of the labels. The neighbourhood of $R$
is the projection onto the second coordinate of all pairs $(\{A,A^c\},[U])$ with $R(U,A)$.
It forgets the unordered pair of $A$ and its complement and contains precisely the
label-preserving isomorphism classes $[U]$ for which some representative $U$ and some
subset $A$ satisfy $R(U,A)$. -/
def neighbourhood (R : UnrootedBinaryTree (Fin n) → Finset (Fin n) → Prop) : Set (TreeClass n) :=
  Prod.snd '' operations R

/-- The TBR neighbourhood consists of the one-step output classes other than the input. -/
theorem mem_tbr_neighbourhood_iff {q : TreeClass n} :
    q ∈ neighbourhood (IsTBRAt T) ↔
      ∃ U, IsTBRStep T U ∧ ¬ T.Iso U ∧ Quot.mk _ U = q := by
  constructor
  · rintro ⟨_, ⟨U, A, h, rfl⟩, rfl⟩
    obtain ⟨hs, hn⟩ := exists_isTBRAt_iff.mp ⟨A, h⟩
    exact ⟨U, hs, hn, rfl⟩
  · rintro ⟨U, hs, hn, rfl⟩
    obtain ⟨A, h⟩ := exists_isTBRAt_iff.mpr ⟨hs, hn⟩
    exact ⟨_, ⟨U, A, h, rfl⟩, rfl⟩

/-- The split statistic Γ: sum the products of the two side sizes over internal edges.
Choosing the side away from the reference leaf `a` counts each split once. -/
noncomputable def splitProductSum (T : UnrootedBinaryTree (Fin n)) (a : Fin n) : ℕ :=
  ∑ A ∈ (clusterSet T a).filter (IsNontrivialSplit n), A.card * Aᶜ.card

/-- Let $T$ be an unrooted binary tree with $n$ labelled leaves and let $a$ be one of
them. Suppose $H$ is the set of clusters of $T$ seen from $a$: each vertex gives the
set of leaves other than $a$ whose paths from $a$ contain that vertex. Write $\Gamma(T,a)$
for the sum over internal edges of the product of the two side sizes, using the side away
from $a$ to count each split once. Then $\Gamma(T,a)$ equals the sum of $|A|(n-|A|)$ over
all clusters $A \in H$ with at least two leaves in $A$ and at least two outside it. The
empty sum is zero. -/
theorem splitProductSum_of_clusterSet_eq {a : Fin n} {H : Finset (Finset (Fin n))}
    (h : clusterSet T a = H) : splitProductSum T a =
      ∑ A ∈ H.filter (IsNontrivialSplit n), A.card * (n - A.card) := by
  simp only [splitProductSum, h, Finset.card_compl, Fintype.card_fin]

/-- A greedy join replaces two distinct sets of leaves in `P` by their union to form
`Q`. Neither set is larger than any remaining set, and their union is a side of an
edge of `T`. Ties are allowed. -/
def GreedyJoin (T : UnrootedBinaryTree (Fin n)) (P Q : Finset (Finset (Fin n))) : Prop :=
  ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ (∀ D ∈ P, D ≠ A → D ≠ B → A.card ≤ D.card ∧ B.card ≤ D.card) ∧
    A ∪ B ∈ edgeSplits T ∧ Q = insert (A ∪ B) ((P.erase A).erase B)

/-- A pair of distinct leaves forming one side of an edge can be joined in the
first step of the greedy construction. -/
theorem greedyJoin_singletons {x y : Fin n} (hne : x ≠ y) (h : {x, y} ∈ edgeSplits T) :
    let P := Finset.univ.image fun z => ({z} : Finset (Fin n))
    GreedyJoin T P (insert {x, y} ((P.erase {x}).erase {y})) := by
  intro P
  refine ⟨{x}, Finset.mem_image_of_mem _ (Finset.mem_univ x), {y},
    Finset.mem_image_of_mem _ (Finset.mem_univ y), by simpa, ?_, by simpa, by simp⟩
  intro D hD _ _
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hD
  simp

/-- An unrooted complete tree on at least three leaves: starting from singletons, one
can join two smallest blocks at a time along splits of `T` until three branches remain
at a common vertex.

Source: ATLAS, *Subtree-size profile of the GFB tree*, setting and complete-tree lemma;
[S. Cleary, M. Fischer and K. St. John, *The GFB Tree and Tree Imbalance Indices*
(§§2 and 4.3, rooted convention)][cleary2025gfb] (not read; unverified). -/
def IsComplete (T : UnrootedBinaryTree (Fin n)) : Prop :=
  ∃ P, P.card = 3 ∧ Relation.ReflTransGen (GreedyJoin T)
    (Finset.univ.image fun x => ({x} : Finset (Fin n))) P

/-- On four leaves, a tree displaying the split with side `{x, y}` for two distinct
leaves `x` and `y` is complete. -/
theorem isComplete_of_quartet_split {T : UnrootedBinaryTree (Fin 4)} {x y : Fin 4}
    (hne : x ≠ y) (h : {x, y} ∈ edgeSplits T) : IsComplete T := by
  let P := Finset.univ.image fun z => ({z} : Finset (Fin 4))
  have hcard : P.card = 4 := by decide
  have hx : {x} ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hy : {y} ∈ P.erase {x} := Finset.mem_erase.mpr
    ⟨by simpa using hne.symm, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
  have hxy : ({x, y} : Finset (Fin 4)) ∉ (P.erase {x}).erase {y} := by
    intro hm
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    have := congrArg Finset.card hz
    simp [hne] at this
  refine ⟨_, ?_, .single (greedyJoin_singletons hne h)⟩
  rw [Finset.card_insert_of_notMem hxy, Finset.card_erase_of_mem hy,
    Finset.card_erase_of_mem hx, hcard]

end Biology.Phylogenetics.TBR
