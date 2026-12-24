/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Pi

/-!
# Leaf cards with known and unknown order

We store each labelled leaf by its unique neighbour; the remaining vertices form the internal
core. This describes undirected simple networks with at least three leaves: an edge between two
leaves would be an entire connected component. Cards, unlike the original network, can have
parallel edges. They are compared by their multiplicities, not by their underlying simple graphs.

Section 3 of van Iersel and Moulton fixes the vertex set of a competing reconstruction. The star
argument in their Theorem 3 instead compares trees of different orders. We separate the conventions
and prove the distinction, even allowing all phylogenetic networks as competitors of the star.
-/

@[expose] public section

namespace Phylogenetics.LeafDeck

open Finset
open scoped Sym2

/-- A labelled graph with `n` internal vertices: `edges` lists unordered internal edges and
`parent` attaches each leaf to one internal vertex. Diagonal entries are not graph edges.
This representation does not fix the order of competitors.
Sources: van Iersel and Moulton, arXiv:1701.08982, §§2–3; internal-core coordinates here. -/
structure Network (X : Type) (n : ℕ) where
  /-- Unordered internal edges, independently of competitor order; diagonal entries are ignored.
  Sources: van Iersel and Moulton, arXiv:1701.08982, §2. -/
  edges : Finset (Sym2 (Fin n))
  /-- The internal neighbour of each leaf label, for either order convention.
  Sources: van Iersel and Moulton, arXiv:1701.08982, §2. -/
  parent : X → Fin n

namespace Network

variable {X : Type} [Fintype X] [DecidableEq X] {n m : ℕ}

/-- The simple graph on the internal vertices alone, before deletion. Its edges are exactly the
nondiagonal pairs listed in `edges`, independently of the known- or unknown-order convention.
Sources: internal-core presentation of van Iersel and Moulton, arXiv:1701.08982, §2. -/
def core (N : Network X n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (N.edges : Set (Sym2 (Fin n)))

/-- Adjacency before deletion: a leaf is adjacent only to its parent, and two distinct internal
vertices are adjacent when their unordered pair is in `edges`. Used for both order conventions.
Sources: internal-core presentation of van Iersel and Moulton, arXiv:1701.08982, §2. -/
def links (N : Network X n) : X ⊕ Fin n → X ⊕ Fin n → Bool
  | .inl _, .inl _ => false
  | .inl x, .inr i | .inr i, .inl x => decide (N.parent x = i)
  | .inr i, .inr j => decide (i ≠ j ∧ s(i, j) ∈ N.edges)

/-- For a finite label set the degree of an internal vertex counts its internal neighbours and
its incident leaves. This is independent of any known-order restriction on competitors.
Sources: van Iersel and Moulton, arXiv:1701.08982, §2. -/
def degree (N : Network X n) (i : Fin n) : ℕ :=
  (univ.filter (fun j : Fin n => N.links (.inr i) (.inr j))).card +
    (univ.filter (fun x : X => N.parent x = i)).card

/-- The internal edges crossing from `S` to its complement. This cut does not refer to the
order of any competing network.
Sources: van Iersel and Moulton, arXiv:1701.08982, §2 (cut edges). -/
def crossing (N : Network X n) (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  N.edges.filter fun e => ∃ i ∈ S, ∃ j : Fin n, j ∉ S ∧ e = s(i, j)

/-- The internal core is nonempty and no nonempty proper subset has an empty edge cut. This is
connectivity of one core, independent of the known- or unknown-order comparison.
Sources: van Iersel and Moulton, arXiv:1701.08982, Definition 2 (connectedness). -/
def coreConnected (N : Network X n) : Prop :=
  0 < n ∧ ∀ S : Finset (Fin n), S ≠ ∅ → S ≠ univ → (N.crossing S).Nonempty

/-- The internal vertices that coalesce with `i` when contracting the blobs: those on the
same side of every singleton-edge cut as `i`. Overlapping blobs coalesce. No restriction on
competitor order is involved.
Sources: van Iersel and Moulton, arXiv:1701.08982, Definition 2 and the split description. -/
def component (N : Network X n) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => ∀ S : Finset (Fin n), (N.crossing S).card = 1 → (i ∈ S ↔ j ∈ S)

/-- With labelled leaves and `n` internal vertices, the core is connected, each internal vertex
has degree at least three, and every internal vertex after contracting the blobs has degree at
least three. Two vertices coalesce exactly when no single-edge cut separates them. The fixed
order of this one graph places no restriction on the order of a competitor.
Sources: van Iersel and Moulton, arXiv:1701.08982, Definitions 1–3. -/
def IsPhylogenetic (N : Network X n) : Prop :=
  N.coreConnected ∧ (∀ i, 3 ≤ N.degree i) ∧ ∀ i,
    let C := N.component i
    3 ≤ (N.crossing C).card + (univ.filter (fun x : X => N.parent x ∈ C)).card

/-- A tree on the labelled leaves has a connected core with one fewer edge than vertices and
internal degrees at least three. This predicate does not fix a competitor's order.
Sources: van Iersel and Moulton, arXiv:1701.08982, Definition 1. -/
def IsPhylogeneticTree (N : Network X n) : Prop :=
  N.coreConnected ∧ (∀ i, 3 ≤ N.degree i) ∧ (N.edges.filter (fun e => ¬ e.IsDiag)).card + 1 = n

/-- A network is decomposable if an internal edge is the sole edge of a cut. No condition on
competitor order enters this structural predicate.
Sources: van Iersel and Moulton, arXiv:1701.08982, §2. -/
def IsDecomposable (N : Network X n) : Prop :=
  ∃ S : Finset (Fin n), (N.crossing S).card = 1

/-- A network is binary if every internal vertex has degree three. This condition is on the
network itself, not on the order or degrees of a competitor.
Sources: van Iersel and Moulton, arXiv:1701.08982, §2. -/
def IsBinary (N : Network X n) : Prop := ∀ i, N.degree i = 3

/-- Level at most `k`: every induced 2-vertex-connected subgraph of the internal core has at
most `k` independent cycles. It suffices to bound all such subgraphs rather than just maximal
blocks, since cycle rank is monotone on connected subgraphs. Bridges have rank zero. No
competitor order is specified.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3, before Proposition 1. -/
def LevelAtMost (N : Network X n) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), (N.core.induce (S : Set (Fin n))).IsVertexConnected 2 →
    (N.core.induce (S : Set (Fin n))).edgeSet.ncard + 1 ≤ S.card + k

/-- With a finite leaf set, deleting `x` retains all internal vertices except its parent when
that parent had degree three. The order of the original competitor need not be known.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3, vertex deletion and suppression. -/
def retained (N : Network X n) (x : X) : Finset (Fin n) :=
  if N.degree (N.parent x) = 3 then univ.erase (N.parent x) else univ

/-- A vertex is present in the card at `x` if it is a leaf other than `x` or a retained internal
vertex. This test is identical for known and unknown order.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3, vertex deletion and suppression. -/
def present (N : Network X n) (x : X) : X ⊕ Fin n → Bool
  | .inl y => decide (y ≠ x)
  | .inr i => decide (i ∈ N.retained x)

/-- Edge multiplicity in the card at `x`. Between surviving distinct neighbours of a suppressed
parent, add one to the original adjacency count; edges incident with an absent vertex count
zero. The formula is the same for cards in the known- and unknown-order conventions.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3, vertex deletion and suppression. -/
def multiplicity (N : Network X n) (x : X) (u v : X ⊕ Fin n) : ℕ :=
  if N.present x u && N.present x v then
    (N.links u v).toNat + (decide (N.degree (N.parent x) = 3 ∧ u ≠ v) &&
      N.links u (.inr (N.parent x)) && N.links v (.inr (N.parent x))).toNat
  else 0

/-- The map `f` matches two leaf cards at `x` if it restricts to a bijection of surviving
internal vertices and, extended by the identity on the labels, preserves edge multiplicities.
This does not equate the original orders.
Sources: van Iersel and Moulton, arXiv:1701.08982, §§2–3, equivalence of pseudo-networks. -/
def matchesVia (N : Network X n) (M : Network X m) (x : X) (f : Fin n → Fin m) : Prop :=
  (N.retained x).image f = M.retained x ∧
  (∀ i ∈ N.retained x, ∀ j ∈ N.retained x, f i = f j → i = j) ∧
  ∀ u v, N.present x u → N.present x v →
    N.multiplicity x u v = M.multiplicity x (Sum.map id f u) (Sum.map id f v)

/-- Two leaf cards agree at `x` if deleting `x` and suppressing its now-degree-two neighbour,
when present, gives isomorphic labelled multigraphs. A bijection between the surviving internal
vertices preserves all edge multiplicities and fixes every remaining label. The original graph
orders need not agree; the same card comparison also applies in the known-order convention.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3, definition of the deck. -/
def CardAgrees (N : Network X n) (M : Network X m) (x : X) : Prop :=
  ∃ f, N.matchesVia M x f

/-- Decidable comparison of cards: for the given finite labelled networks and deletion label,
check the finitely many internal maps. This decision does not assume known order.
Sources: derived here from the card definition in van Iersel and Moulton, arXiv:1701.08982, §3. -/
instance decidableCardAgrees (N : Network X n) (M : Network X m) (x : X) :
    Decidable (N.CardAgrees M x) := by
  unfold CardAgrees matchesVia
  infer_instance

/-- Label-fixing isomorphism: a bijection of internal vertices preserves adjacency between all
vertices and is the identity on leaves. Equal order is a consequence, not a hypothesis.
Sources: van Iersel and Moulton, arXiv:1701.08982, §2. -/
def Isomorphic (N : Network X n) (M : Network X m) : Prop :=
  ∃ f : Fin n ≃ Fin m, ∀ u v, N.links u v = M.links (Sum.map id f u) (Sum.map id f v)

/-- A set `U` of leaf cards determines `N` in the unknown-order convention if every
phylogenetic network on the same labels, with any number of internal vertices and isomorphic
cards at all `x ∈ U`, is label-fixing isomorphic to `N`.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3 and Theorem 3; unlike the literal §3
convention this definition does not supply the order. -/
def Determines (N : Network X n) (U : Finset X) : Prop :=
  ∀ (m : ℕ) (M : Network X m), M.IsPhylogenetic → (∀ x ∈ U, M.CardAgrees N x) → M.Isomorphic N

/-- `k` is the unknown-order leaf-reconstruction number if it is the least size of a set of
labelled cards determining the network against all phylogenetic competitors, without a known
vertex count. This predicate assigns no spurious number to a nonreconstructible network.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3 and Theorem 3 (unknown-order variant). -/
def HasReconstructionNumber (N : Network X n) (k : ℕ) : Prop :=
  IsLeast {j | ∃ U : Finset X, U.card = j ∧ N.Determines U} k

/-- The five-leaf star has one internal vertex and all five leaves attached to it. It is the
same six-vertex graph in both the known-order and unknown-order comparisons.
Sources: van Iersel and Moulton, arXiv:1701.08982, Theorem 3, star case. -/
def fiveStar : Network (Fin 5) 1 := ⟨∅, fun _ => 0⟩

private def cherry (P : Finset (Fin 5)) : Network (Fin 5) 2 :=
  ⟨{s(0, 1)}, fun y => if y ∈ P then 0 else 1⟩

/-- At known order six, any graph comprising five labelled leaves and one internal vertex is
isomorphic to the five-leaf star, without inspecting a card. No tree or connectivity hypothesis
is needed in these core coordinates. The unknown-order conclusion is separate.
Sources: derived here from van Iersel and Moulton, arXiv:1701.08982, §§2–3. -/
theorem fiveStar_knownOrder (M : Network (Fin 5) 1) : M.Isomorphic fiveStar := by
  refine ⟨Equiv.refl _, ?_⟩
  rintro (a | i) (b | j)
  · rfl
  · simp [links, fiveStar, Subsingleton.elim (M.parent a) j, Subsingleton.elim j 0]
  · simp [links, fiveStar, Subsingleton.elim (M.parent b) i, Subsingleton.elim i 0]
  · simp [links, Subsingleton.elim i j]

private theorem retained_card_eq {N : Network X n} {M : Network X m} {x : X}
    (h : N.CardAgrees M x) : (N.retained x).card = (M.retained x).card := by
  obtain ⟨f, himg, hinj, -⟩ := h
  rw [← himg, Finset.card_image_of_injOn hinj]

private theorem star_retained (x : Fin 5) : (fiveStar.retained x).card = 1 := by
  revert x
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction enumerates the finite internal edge sets and leaf attachments.
private theorem twoCenters_not_three (E : Finset (Sym2 (Fin 2))) (p : Fin 5 → Fin 2) :
    let M : Network (Fin 5) 2 := ⟨E, p⟩
    (∀ i, 3 ≤ M.degree i) → ¬ (M.degree (p 0) = 3 ∧ M.degree (p 1) = 3 ∧ M.degree (p 2) = 3) := by
  revert E p
  decide

private theorem three_determine_star : fiveStar.Determines {0, 1, 2} := by
  intro m M hM hcards
  have hc (x : Fin 5) (hx : x ∈ ({0, 1, 2} : Finset (Fin 5))) : (M.retained x).card = 1 :=
    (retained_card_eq (hcards x hx)).trans (star_retained x)
  have hn := hc 0 (by decide)
  have hm : m = 1 ∨ m = 2 := by
    unfold retained at hn
    split at hn <;> simp [Finset.card_erase_of_mem] at hn <;> omega
  rcases hm with rfl | rfl
  · exact fiveStar_knownOrder M
  have hs (x : Fin 5) (hx : x ∈ ({0, 1, 2} : Finset (Fin 5))) : M.degree (M.parent x) = 3 := by
    by_contra h
    have := hc x hx
    simp [retained, h] at this
  exact (twoCenters_not_three M.edges M.parent hM.2.1
    ⟨hs 0 (by decide), hs 1 (by decide), hs 2 (by decide)⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction enumerates the finite internal edge sets and leaf attachments.
private theorem cherry_witness : ∀ P : Finset (Fin 5), P.card = 2 →
    (cherry P).IsPhylogenetic ∧ (cherry P).IsPhylogeneticTree ∧
    ∀ x ∈ P, (cherry P).matchesVia fiveStar x (fun _ => 0) := by
  have net : ∀ P : Finset (Fin 5), P.card = 2 → (cherry P).IsPhylogenetic := by
    unfold IsPhylogenetic coreConnected
    dsimp only
    decide
  have tree : ∀ P : Finset (Fin 5), P.card = 2 → (cherry P).IsPhylogeneticTree := by
    unfold IsPhylogeneticTree coreConnected
    decide
  have matching : ∀ P : Finset (Fin 5), P.card = 2 →
      ∀ x ∈ P, (cherry P).matchesVia fiveStar x (fun _ => 0) := by
    unfold matchesVia
    decide
  exact fun P hP => ⟨net P hP, tree P hP, matching P hP⟩

/-- Given any two distinct deletion labels on the five-leaf star, there is a seven-vertex
phylogenetic tree with matching cards at both labels but not isomorphic to the star. The
competing tree puts the two selected leaves in one cherry and the other three at the other
center. It is admissible only when the order is unknown.
Hypothesis: `P` is a two-element subset of the five leaf labels.
Sources: van Iersel and Moulton, arXiv:1701.08982, Theorem 3; SIAM J. Discrete Math. 32
(2018), Theorem 6.2, star case. -/
theorem fiveStar_sevenVertex_competitor (P : Finset (Fin 5)) (hP : P.card = 2) :
    ∃ M : Network (Fin 5) 2, M.IsPhylogenetic ∧ M.IsPhylogeneticTree ∧ ¬ M.Isomorphic fiveStar ∧
      ∀ x ∈ P, M.CardAgrees fiveStar x := by
  obtain ⟨hnet, htree, hmatch⟩ := cherry_witness P hP
  refine ⟨cherry P, hnet, htree, ?_, fun x hx => ⟨_, hmatch x hx⟩⟩
  rintro ⟨e, -⟩
  have := Fintype.card_congr e
  simp at this

/-- The five-labelled-leaf star is phylogenetic and is a tree. With unknown order its
leaf-reconstruction number is exactly three against all phylogenetic networks, not just trees.
At known order six the star needs no cards (`fiveStar_knownOrder`).
Sources: van Iersel and Moulton, arXiv:1701.08982, Theorem 3; the distinction between the
fixed-order convention of §3 and the unknown-order star argument is made explicit here. -/
theorem fiveStar_unknownOrder : fiveStar.IsPhylogenetic ∧ fiveStar.IsPhylogeneticTree ∧
    fiveStar.HasReconstructionNumber 3 := by
  refine ⟨?_, ?_, ⟨{0, 1, 2}, by decide, three_determine_star⟩, ?_⟩
  · unfold IsPhylogenetic coreConnected
    decide
  · unfold IsPhylogeneticTree coreConnected
    decide
  · rintro j ⟨U, rfl, hU⟩
    by_contra! h
    obtain ⟨P, hUP, -, hP⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ U)
      (show U.card ≤ 2 by omega) (show 2 ≤ (univ : Finset (Fin 5)).card by decide)
    obtain ⟨M, hM, -, hne, hcards⟩ := fiveStar_sevenVertex_competitor P hP
    exact hne (hU 2 M hM fun x hx => hcards x (hUP hx))

/-- In the known-order convention `U` determines `N` if every phylogenetic network with the
same labels and the same number of internal vertices matching the cards indexed by `U` is
label-fixing isomorphic to `N`. Unlike `Determines`, it does not compare different orders.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3, definition of a reconstruction. -/
def DeterminesAtKnownOrder {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (N : Network X n) (U : Finset X) : Prop :=
  ∀ M : Network X n, M.IsPhylogenetic → (∀ x ∈ U, M.CardAgrees N x) → M.Isomorphic N

/-- For the star on five labelled leaves, the least number of determining cards is zero when
its six-vertex order is known, but three when the competitor's order is unknown. Both minima
compare against all phylogenetic networks (not only trees) on those labels.
Sources: van Iersel and Moulton, arXiv:1701.08982, §3 and Theorem 3; separation derived here. -/
theorem fiveStar_separation :
    IsLeast {k | ∃ U : Finset (Fin 5), U.card = k ∧ fiveStar.DeterminesAtKnownOrder U} 0 ∧
      fiveStar.HasReconstructionNumber 3 :=
  ⟨⟨⟨∅, rfl, fun M _ _ => fiveStar_knownOrder M⟩, fun _ _ => Nat.zero_le _⟩,
    fiveStar_unknownOrder.2.2⟩

/-- Any superset of a determining set of leaf cards also determines the same network, with
no known-order constraint on competitors.
Hypotheses: `U` determines `N` in the unknown-order convention and `U ⊆ W`.
Sources: derived here from van Iersel and Moulton, arXiv:1701.08982, §3. -/
theorem Determines.mono {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    {N : Network X n} {U W : Finset X} (hU : N.Determines U) (hUW : U ⊆ W) : N.Determines W :=
  fun m M hM h => hU m M hM fun x hx => h x (hUW hx)

end Network

namespace TreeSplits

open Cslib.Bioinformatics.Phylogenetics.Splits

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A family of oriented split sides on a finite label set: every member is nonempty, its
complement is a member, every singleton is present, and the splits are pairwise compatible.
When there are at least two labels, such a family specifies an unrooted phylogenetic tree up
to label-fixing isomorphism. It need not be binary and its order is not supplied. The predicate
itself also makes sense on smaller label sets; no tree interpretation there is asserted.
Sources: Semple and Steel, *Phylogenetics* (2003), Theorem 3.1.4 (splits-equivalence theorem);
van Iersel and Moulton, arXiv:1701.08982, §2 and proof of Theorem 1. -/
def IsTreeSystem (T : Finset (Finset X)) : Prop :=
  (∀ A ∈ T, A.Nonempty ∧ Aᶜ ∈ T) ∧ (∀ x, {x} ∈ T) ∧ ∀ A ∈ T, ∀ B ∈ T, Compatible A B

/-- The card at `x` of a tree given by its oriented edge splits consists of their restrictions
to the other leaves. Equal restricted sides coalesce under suppression. The empty side is
retained as a common marker for the removed pendant edge; it carries no information about
order. The same cards are used for known-order and unknown-order comparisons.
Sources: van Iersel and Moulton, arXiv:1701.08982, proof of Theorem 1. -/
def cardAt (T : Finset (Finset X)) (x : X) : Finset (Finset X) := T.image (·.erase x)

private theorem recover_large {T R : Finset (Finset X)} (hT : IsTreeSystem T) (hR : IsTreeSystem R)
    (hcards : ∀ x, cardAt T x = cardAt R x) {A : Finset X} (hA : A ∈ T) (hlarge : 2 < A.card) :
    A ∈ R := by
  by_contra hmissing
  have damaged (x : X) (hx : x ∈ A) : A.erase x ∈ R := by
    have h : A.erase x ∈ cardAt R x := hcards x ▸ Finset.mem_image_of_mem (·.erase x) hA
    obtain ⟨B, hB, heq⟩ := Finset.mem_image.mp h
    by_cases hb : x ∈ B
    · have eq := congrArg (insert x) heq
      change insert x (B.erase x) = insert x (A.erase x) at eq
      rw [Finset.insert_erase hb, Finset.insert_erase hx] at eq
      exact (hmissing (eq ▸ hB)).elim
    · change B.erase x = A.erase x at heq
      rw [Finset.erase_eq_of_notMem hb] at heq
      exact heq ▸ hB
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlarge
  obtain ⟨w, hw⟩ := (hT.1 _ (hT.1 _ hA).2).1
  have hw' : w ∉ A := Finset.mem_compl.mp hw
  have hcomp := hR.2.2 _ (damaged x hx) _ (damaged y hy)
  rcases (compatible_iff_nested_or_disjoint (a := w) (by simp [hw']) (by simp [hw'])).mp hcomp
    with h | h | h
  · exact (Finset.notMem_erase y A) (h (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩))
  · exact (Finset.notMem_erase x A) (h (Finset.mem_erase.mpr ⟨hxy, hx⟩))
  · exact Finset.disjoint_left.mp h (Finset.mem_erase.mpr ⟨hxz.symm, hz⟩)
      (Finset.mem_erase.mpr ⟨hyz.symm, hz⟩)

/-- Two unrooted phylogenetic trees on the same finite set of at least five labels, expressed
by their complete compatible oriented edge-split systems, coincide if their leaf cards coincide
at every label. The vertex count is unknown: no equality between the numbers of splits of the
two trees is assumed. This compares trees, not arbitrary competing networks.
Hypothesis: `T` and `R` are complete compatible tree split systems on the same finite labels.
Hypothesis: there are at least five labels.
Hypothesis: the two split cards agree at each label.
Sources: van Iersel and Moulton, arXiv:1701.08982, Theorem 1 (tree-to-tree argument);
Semple and Steel, *Phylogenetics* (2003), Theorem 3.1.4. -/
theorem eq_of_leafCards {T R : Finset (Finset X)} (hT : IsTreeSystem T) (hR : IsTreeSystem R)
    (hX : 5 ≤ Fintype.card X) (hcards : ∀ x, cardAt T x = cardAt R x) : T = R := by
  suffices sub : ∀ (P Q : Finset (Finset X)), IsTreeSystem P → IsTreeSystem Q →
      (∀ x, cardAt P x = cardAt Q x) → P ⊆ Q from
    Finset.Subset.antisymm (sub T R hT hR hcards) (sub R T hR hT fun x => (hcards x).symm)
  intro P Q hP hQ h A hA
  by_cases hlarge : 2 < A.card
  · exact recover_large hP hQ h hA hlarge
  · have hsum := Finset.card_add_card_compl A
    have hc := recover_large hP hQ h (hP.1 _ hA).2 (by omega)
    simpa using (hQ.1 _ hc).2

end TreeSplits

end Phylogenetics.LeafDeck
