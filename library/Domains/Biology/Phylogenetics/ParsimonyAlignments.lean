/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
import CSLibExt.Bioinformatics.Phylogenetics.TreeBridge

/-!
# Parsimony $A_k$-alignments of unrooted binary phylogenetic trees

For an unrooted binary phylogenetic tree $T$ on a finite taxon set $X$ and a binary character
$f : X \to \{\mathrm{false}, \mathrm{true}\}$, the parsimony score $l(f, T)$ is the least number
of edges whose ends get different states, over all assignments of states to the vertices of $T$
that agree with $f$ at the leaves (`parsimonyScore`, the character length `charLength`). The
$A_k$-alignment of $T$ is the set of binary characters of score $k$ (`alignment`).

## Main results

* `parsimonyScore_eq_of_iso`, `alignment_eq_of_iso`: isomorphic trees, through an isomorphism
  that fixes every leaf label, give every character the same score and have the same
  $A_k$-alignments.
* `parsimonyScore_not`: complementing a character keeps its score.
* `parsimonyScore_le_card`, `one_le_parsimonyScore`, `alignment_eq_empty_of_lt`: the score of a
  character is at most the number of taxa in either state, and at least $1$ when both states
  occur; the $A_k$-alignment is empty when $T$ has fewer than $2k$ leaves.
* `image_charSplit_alignment_one`: the sets of taxa in state $\mathrm{true}$ of the characters of
  score $1$ are exactly the sides of the edges of $T$, its splits.

The four pending subtrees around an inner edge, used for the criterion on nearest neighbour
interchanges, are measured by `nniPendingScore`. The counting formula, the determination, for
$k \ge 1$, of trees with at least $2k + 3$ leaves by their $A_k$-alignments and the criterion are
stated as targets in `WantedExt.Biology.Phylogenetics.ParsimonyAlignmentsWanted`.

## References

* [M. Wilde and M. Fischer, *A complete characterization of pairs of binary phylogenetic trees with
  identical $A_k$-alignments* (§2.1, §2.2 and §3.2)][wilde2025characterization]
  (not read; unverified).
-/

@[expose] public section

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
open Cslib.Bioinformatics.Phylogenetics.Splits (charSplit compl_edgeSide edgeSide edgeSplits)
open Cslib.Bioinformatics.Phylogenetics.TreeBridge (edgeSide_eq_side
  isBinaryPhylogeneticTree_of_unrooted reachable_deleteEdges_iff_dist_lt)
open Cslib.Bioinformatics.Phylogenetics.NeighborJoining (side_nonempty)

namespace Domains.Biology.Phylogenetics.ParsimonyAlignments

variable {X : Type}

/-- Let $T$ be an unrooted binary phylogenetic tree on a set $X$ of taxa. The **parsimony score**
$l(f, T)$ of a binary character $f : X \to \{\mathrm{false}, \mathrm{true}\}$ is the least
number of edges of $T$ whose two ends get different states, over all assignments of states to the
vertices of $T$ that agree with $f$ at the leaves. It is the character length `charLength` of $f$
on the tree with its leaves labelled by $X$.

Source: [M. Wilde and M. Fischer, *A complete characterization of pairs of binary phylogenetic
trees with identical $A_k$-alignments* (§2.1, the definition of the parsimony
score)][wilde2025characterization] (not read; unverified). -/
noncomputable def parsimonyScore (T : UnrootedBinaryTree X) (f : X → Bool) : ℕ :=
  charLength T.G (fun x ↦ (T.label x).val) f

open Classical in
/-- Let $T$ be an unrooted binary phylogenetic tree on a finite set $X$ of taxa. The
**$A_k$-alignment** $A_k(T)$ of $T$ is the set of binary characters
$f : X \to \{\mathrm{false}, \mathrm{true}\}$ whose parsimony score on $T$ is $k$. A character
and its complement are different characters.

Source: [M. Wilde and M. Fischer, *A complete characterization of pairs of binary phylogenetic
trees with identical $A_k$-alignments* (§2.1, the definition of
$A_k(T)$)][wilde2025characterization] (not read; unverified). -/
noncomputable def alignment [Fintype X] (T : UnrootedBinaryTree X) (k : ℕ) : Finset (X → Bool) :=
  Finset.univ.filter fun f ↦ parsimonyScore T f = k

open Classical in
/-- Let $u$ and $v$ be vertices of an unrooted binary phylogenetic tree $T$ on a finite set of taxa,
in practice the two ends of an inner edge (an edge neither of whose ends is a leaf). The
**pending-subtree score** $s$ is the sum, over the neighbours $w \ne v$ of $u$ and the neighbours
$w \ne u$ of $v$, of $\lfloor (n_w - 1)/2 \rfloor$, where $n_w$ is the number of taxa whose leaf is
closer to $w$ than to $u$, respectively to $v$ (`edgeSide`): the leaves of the subtree hanging at
$w$.

Source: [M. Wilde and M. Fischer, *A complete characterization of pairs of binary phylogenetic
trees with identical $A_k$-alignments* (§2.2, Proposition 3, the quantity
$s(T, \widetilde T)$)][wilde2025characterization] (not read; unverified). -/
noncomputable def nniPendingScore [Fintype X] (T : UnrootedBinaryTree X) (u v : T.V) : ℕ :=
  ∑ w ∈ (T.G.neighborFinset u).erase v, ((edgeSide T u w).card - 1) / 2 +
    ∑ w ∈ (T.G.neighborFinset v).erase u, ((edgeSide T v w).card - 1) / 2

/-! ### Invariance under isomorphisms -/

/-- Transporting a state assignment along a graph isomorphism keeps its changing number. -/
private theorem changeNumber_comp_symm {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') (σ : V → Bool) :
    changeNumber G' (σ ∘ e.symm) = changeNumber G σ := by
  classical
  unfold changeNumber
  symm
  refine Finset.card_bij' (fun s _ ↦ Sym2.map e s) (fun s _ ↦ Sym2.map e.symm s)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
  · rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hs ⊢
    induction s using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      rw [SimpleGraph.mem_edgeSet] at hs
      refine ⟨e.map_adj_iff.mpr hs.1, ?_⟩
      simpa [Changed] using hs.2
  · rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hs ⊢
    induction s using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      rw [SimpleGraph.mem_edgeSet] at hs
      refine ⟨?_, by simpa [Changed] using hs.2⟩
      have := e.symm.map_adj_iff.mpr hs.1
      simpa using this
  · simp [Sym2.map_map]
  · simp [Sym2.map_map]

/-- **Isomorphic trees give every character the same parsimony score.** If a graph isomorphism
from $T$ to $T'$ sends the leaf of every taxon of $T$ to the leaf of the same taxon of $T'$, then
$l(f, T) = l(f, T')$ for every binary character $f$.

Source: derived here. -/
theorem parsimonyScore_eq_of_iso {T T' : UnrootedBinaryTree X} (h : T.Iso T') (f : X → Bool) :
    parsimonyScore T f = parsimonyScore T' f := by
  obtain ⟨e, he⟩ := h
  have hset : {c | ∃ σ : T.V → Bool, IsExtension (fun x ↦ (T.label x).val) f σ ∧
        changeNumber T.G σ = c} =
      {c | ∃ σ : T'.V → Bool, IsExtension (fun x ↦ (T'.label x).val) f σ ∧
        changeNumber T'.G σ = c} := by
    ext c
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨σ ∘ e.symm, fun x ↦ ?_, changeNumber_comp_symm e σ⟩
      simp only [Function.comp_apply, ← he x, RelIso.symm_apply_apply]
      exact hσ x
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨σ ∘ e, fun x ↦ ?_, ?_⟩
      · simp only [Function.comp_apply, he x]
        exact hσ x
      · have := changeNumber_comp_symm e (σ ∘ e)
        rw [← this]
        congr 1
        funext w
        simp
  unfold parsimonyScore charLength
  rw [hset]

/-- **Isomorphic trees have the same $A_k$-alignments.** If a graph isomorphism from $T$ to $T'$
sends the leaf of every taxon of $T$ to the leaf of the same taxon of $T'$, then
$A_k(T) = A_k(T')$ for every $k$.

Source: derived here. -/
theorem alignment_eq_of_iso [Fintype X] {T T' : UnrootedBinaryTree X} (h : T.Iso T') (k : ℕ) :
    alignment T k = alignment T' k := by
  classical
  ext f
  simp [alignment, parsimonyScore_eq_of_iso h f]

/-! ### Complementing a character -/

/-- **Complementing a character keeps its score.** For every binary character $f$ on an unrooted
binary phylogenetic tree $T$, the character $\bar f$ with $\bar f(x) = \lnot f(x)$ for every taxon
$x$ has $l(\bar f, T) = l(f, T)$.

Source: derived here. -/
theorem parsimonyScore_not (T : UnrootedBinaryTree X) (f : X → Bool) :
    parsimonyScore T (fun x ↦ !f x) = parsimonyScore T f := by
  have hch (σ : T.V → Bool) : changeNumber T.G (fun w ↦ !σ w) = changeNumber T.G σ := by
    unfold changeNumber
    congr 1
    ext s
    simp only [Finset.mem_filter]
    induction s using Sym2.ind with
    | _ a b => simp [Changed]
  have hset : {c | ∃ σ : T.V → Bool, IsExtension (fun x ↦ (T.label x).val) (fun x ↦ !f x) σ ∧
        changeNumber T.G σ = c} =
      {c | ∃ σ : T.V → Bool, IsExtension (fun x ↦ (T.label x).val) f σ ∧
        changeNumber T.G σ = c} := by
    ext c
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨fun w ↦ !σ w, fun x ↦ by simpa using congrArg (!·) (hσ x), hch σ⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨fun w ↦ !σ w, fun x ↦ by simpa using congrArg (!·) (hσ x), hch σ⟩
  unfold parsimonyScore charLength
  rw [hset]

/-! ### Small trees have empty alignments -/

/-- The changing number is at most the size of any set of edges containing every changed edge. -/
private theorem changeNumber_le_card {V : Type} [Fintype V] (G : SimpleGraph V) (σ : V → Bool)
    (E : Finset (Sym2 V)) (h : ∀ s ∈ G.edgeSet, Changed σ s → s ∈ E) :
    changeNumber G σ ≤ E.card := by
  classical
  unfold changeNumber
  refine Finset.card_le_card fun s hs ↦ ?_
  rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hs
  exact h s hs.1 hs.2

/-- **The score is at most the number of taxa in either state.** For every binary character $f$
on an unrooted binary phylogenetic tree $T$ on a finite set of taxa and every state $b$, $l(f, T)$
is at most the number of taxa $x$ with $f(x) = b$.

Source: derived here. -/
theorem parsimonyScore_le_card [Fintype X] (T : UnrootedBinaryTree X) (f : X → Bool) (b : Bool) :
    parsimonyScore T f ≤ (Finset.univ.filter fun x ↦ f x = b).card := by
  classical
  -- Give every vertex that is not a leaf the state other than `b`: then only the edges at the
  -- leaves in state `b` can change.
  let σ : T.V → Bool := fun w ↦
    if hw : T.G.degree w = 1 then f (T.label.symm ⟨w, hw⟩) else !b
  have hext : IsExtension (fun x ↦ (T.label x).val) f σ := fun x ↦ by
    simp only [σ, (T.label x).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hle : changeNumber T.G σ ≤ (Finset.univ.filter fun x ↦ f x = b).card := by
    refine (changeNumber_le_card T.G σ ((Finset.univ.filter fun x ↦ f x = b).biUnion
      fun x ↦ T.G.incidenceFinset (T.label x).val) fun s hs hch ↦ ?_).trans ?_
    · induction s using Sym2.ind with
      | _ u w =>
        simp only [Changed, Sym2.lift_mk] at hch
        rw [SimpleGraph.mem_edgeSet] at hs
        rw [Finset.mem_biUnion]
        -- one end is in state `b`, and only a leaf in state `b` can be
        have key : ∀ y : T.V, σ y = b → ∃ x, f x = b ∧ (T.label x).val = y := by
          intro y hy
          by_cases hd : T.G.degree y = 1
          · refine ⟨T.label.symm ⟨y, hd⟩, ?_, by simp⟩
            simpa only [σ, hd, ↓reduceDIte] using hy
          · simp only [σ, hd, ↓reduceDIte] at hy
            cases b <;> simp at hy
        have hb : σ u = b ∨ σ w = b := by
          cases hu : σ u <;> cases hw : σ w <;> cases b <;> simp_all
        rcases hb with hb | hb
        · obtain ⟨x, hx, rfl⟩ := key u hb
          refine ⟨x, by simp [hx], ?_⟩
          rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]
          exact ⟨SimpleGraph.mem_edgeFinset.mpr hs, Sym2.mem_mk_left _ _⟩
        · obtain ⟨x, hx, rfl⟩ := key w hb
          refine ⟨x, by simp [hx], ?_⟩
          rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]
          exact ⟨SimpleGraph.mem_edgeFinset.mpr hs, Sym2.mem_mk_right _ _⟩
    · refine Finset.card_biUnion_le.trans ?_
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [SimpleGraph.card_incidenceFinset_eq_degree, (T.label x).property]
  unfold parsimonyScore charLength
  refine le_trans (Nat.sInf_le ?_) hle
  exact ⟨σ, hext, rfl⟩

/-- A state assignment that changes some edge has positive changing number. -/
private theorem one_le_changeNumber {V : Type} [Fintype V] (G : SimpleGraph V) (σ : V → Bool)
    {s : Sym2 V} (hs : s ∈ G.edgeSet) (hch : Changed σ s) : 1 ≤ changeNumber G σ := by
  classical
  unfold changeNumber
  exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hs, hch⟩⟩

/-- **A character that takes both states has positive score.** If two taxa $x$ and $y$ of an
unrooted binary phylogenetic tree $T$ are in different states under the binary character $f$, then
$l(f, T) \ge 1$.

Source: derived here. -/
theorem one_le_parsimonyScore (T : UnrootedBinaryTree X) {f : X → Bool} {x y : X}
    (hxy : f x ≠ f y) : 1 ≤ parsimonyScore T f := by
  classical
  let σ₀ : T.V → Bool := fun w ↦
    if hw : T.G.degree w = 1 then f (T.label.symm ⟨w, hw⟩) else false
  have hext : IsExtension (fun x ↦ (T.label x).val) f σ₀ := fun x ↦ by
    simp only [σ₀, (T.label x).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  unfold parsimonyScore charLength
  refine le_csInf ⟨_, σ₀, hext, rfl⟩ ?_
  rintro c ⟨σ, hσ, rfl⟩
  -- on the path between the leaves of `x` and `y`, some edge changes
  obtain ⟨w⟩ := T.isTree.connected.preconnected (T.label x).val (T.label y).val
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart {v | σ v = f x} (hσ x)
    (fun h ↦ hxy ((hσ y).symm.trans h).symm)
  refine one_le_changeNumber T.G σ d.edge_mem ?_
  change σ d.fst ≠ σ d.snd
  exact fun h ↦ hd2 (h.symm.trans hd1)

/-- **Small trees have empty $A_k$-alignments.** For an unrooted binary phylogenetic tree $T$ on a
finite set of fewer than $2k$ taxa, no binary character has parsimony score $k$, that is,
$A_k(T) = \emptyset$.

Source: [M. Wilde and M. Fischer, *A complete characterization of pairs of binary phylogenetic
trees with identical $A_k$-alignments* (§3.2, p. 12)][wilde2025characterization]
(not read; unverified). -/
theorem alignment_eq_empty_of_lt [Fintype X] (T : UnrootedBinaryTree X) {k : ℕ}
    (hk : Fintype.card X < 2 * k) : alignment T k = ∅ := by
  classical
  ext f
  simp only [alignment, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  intro hf
  have h1 := parsimonyScore_le_card T f true
  have h2 := parsimonyScore_le_card T f false
  have hsum : (Finset.univ.filter fun x ↦ f x = true).card +
      (Finset.univ.filter fun x ↦ f x = false).card = Fintype.card X := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun x _ h h' ↦ by
      rw [h] at h'; exact Bool.true_eq_false.mp h' |>.elim)]
    convert Finset.card_univ (α := X)
    ext x
    cases f x <;> simp
  omega

/-! ### Characters of score one -/

/-- A state assignment that changes no edge of $G$ other than $e$ takes one value on each connected
component of $G$ with $e$ deleted. -/
private theorem state_eq_of_reachable {V : Type} {G : SimpleGraph V} {σ : V → Bool} {e : Sym2 V}
    (hunch : ∀ a b, G.Adj a b → s(a, b) ≠ e → σ a = σ b) {z w : V}
    (h : (G.deleteEdges {e}).Reachable z w) : σ z = σ w := by
  by_contra hne
  obtain ⟨c⟩ := h
  obtain ⟨d, -, hd1, hd2⟩ := c.exists_boundary_dart {v | σ v = σ z} rfl
    (fun h ↦ hne h.symm)
  obtain ⟨hadj, he⟩ := SimpleGraph.deleteEdges_adj.mp d.adj
  exact hd2 ((hunch _ _ hadj fun h ↦ he (Set.mem_singleton_iff.mpr h)).symm.trans hd1)

/-- **A character of score one gives a split of the tree.** If a binary character $f$ has
parsimony score $1$ on an unrooted binary phylogenetic tree $T$ on a finite set of taxa, then the
set of taxa $x$ with $f(x) = \mathrm{true}$ is one side of an edge of $T$, that is, one of the
splits of $T$ (`edgeSplits`).

Source: [M. Wilde and M. Fischer, *A complete characterization of pairs of binary phylogenetic
trees with identical $A_k$-alignments* (§2.1, p. 3)][wilde2025characterization]
(not read; unverified). -/
theorem charSplit_mem_edgeSplits_of_mem_alignment_one [Fintype X] [DecidableEq X]
    {T : UnrootedBinaryTree X} {f : X → Bool} (hf : f ∈ alignment T 1) :
    charSplit f ∈ edgeSplits T := by
  classical
  simp only [alignment, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  -- a minimal extension changes exactly one edge
  have hne : {c | ∃ σ : T.V → Bool, IsExtension (fun x ↦ (T.label x).val) f σ ∧
      changeNumber T.G σ = c}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    unfold parsimonyScore charLength at hf
    rw [h, Nat.sInf_empty] at hf
    exact zero_ne_one hf
  have hmem := Nat.sInf_mem hne
  unfold parsimonyScore charLength at hf
  rw [hf] at hmem
  obtain ⟨σ, hσ, hch⟩ := hmem
  unfold changeNumber at hch
  have hch' : (T.G.edgeFinset.filter (Changed σ)).card = 1 := by convert hch
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hch'
  have he₀mem := (Finset.ext_iff.mp he₀ e₀).mpr (Finset.mem_singleton_self e₀)
  rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₀mem
  obtain ⟨hedge, hchanged⟩ := he₀mem
  induction e₀ using Sym2.ind with
  | _ p q =>
    rw [SimpleGraph.mem_edgeSet] at hedge
    simp only [Changed, Sym2.lift_mk] at hchanged
    have hunch : ∀ a b, T.G.Adj a b → s(a, b) ≠ s(p, q) → σ a = σ b := by
      intro a b hab hne'
      by_contra hd
      have hmemab := (Finset.ext_iff.mp he₀ s(a, b)).mp (Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hab, by simpa [Changed] using hd⟩)
      exact hne' (Finset.mem_singleton.mp hmemab)
    have hunch' : ∀ a b, T.G.Adj a b → s(a, b) ≠ s(q, p) → σ a = σ b := fun a b hab h ↦
      hunch a b hab fun h' ↦ h (h'.trans Sym2.eq_swap)
    -- the leaves closer to `q` have the state of `q`, the others that of `p`
    have hside : ∀ x, f x = σ q ↔ x ∈ edgeSide T p q := by
      intro x
      rw [← hσ x]
      simp only [edgeSide, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label x).val hedge with h | h
      · have hr := (reachable_deleteEdges_iff_dist_lt T.isTree hedge.symm _).mpr
          (by omega : T.G.dist (T.label x).val q < T.G.dist (T.label x).val p)
        exact ⟨fun _ ↦ by omega, fun _ ↦ state_eq_of_reachable hunch' hr⟩
      · have hr := (reachable_deleteEdges_iff_dist_lt T.isTree hedge _).mpr
          (by omega : T.G.dist (T.label x).val p < T.G.dist (T.label x).val q)
        have hp := state_eq_of_reachable hunch hr
        exact ⟨fun hq ↦ absurd (hp.symm.trans hq) hchanged, fun _ ↦ by omega⟩
    have hpq : (p, q) ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun e : T.V × T.V ↦ T.G.Adj e.1 e.2) := by simp [hedge]
    have hqp : (q, p) ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun e : T.V × T.V ↦ T.G.Adj e.1 e.2) := by simp [hedge.symm]
    cases hσq : σ q
    · -- the taxa in state `true` are on the side of `p`
      refine Finset.mem_image.mpr ⟨(q, p), hqp, ?_⟩
      ext x
      simp only [charSplit, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← compl_edgeSide T hedge, Finset.mem_compl, ← hside x, hσq]
      cases f x <;> simp
    · refine Finset.mem_image.mpr ⟨(p, q), hpq, ?_⟩
      ext x
      simp only [charSplit, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hside x, hσq]

/-- The character that puts in state `true` the taxa on one side of an edge has parsimony score
one. -/
private theorem parsimonyScore_edgeSide [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)
    {p q : T.V} (hpq : T.G.Adj p q) :
    parsimonyScore T (fun x ↦ decide (x ∈ edgeSide T p q)) = 1 := by
  apply le_antisymm
  · -- the assignment "closer to `q` than to `p`" changes only the edge `{p, q}`
    let σ : T.V → Bool := fun w ↦ decide (T.G.dist w q < T.G.dist w p)
    have hext : IsExtension (fun x ↦ (T.label x).val)
        (fun x ↦ decide (x ∈ edgeSide T p q)) σ := fun x ↦ by
      simp [σ, edgeSide]
    have hle : changeNumber T.G σ ≤ ({s(p, q)} : Finset (Sym2 T.V)).card := by
      refine changeNumber_le_card T.G σ _ fun s hs hch ↦ ?_
      induction s using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at hs
        rw [Finset.mem_singleton]
        by_contra hne
        have hadj : (T.G.deleteEdges {s(q, p)}).Adj a b := by
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hs, fun h ↦ hne (h.trans Sym2.eq_swap)⟩
        have hiff := reachable_deleteEdges_iff_dist_lt T.isTree hpq.symm
        have hab : σ a = σ b := decide_eq_decide.mpr ((hiff a).symm.trans
          (⟨fun h ↦ hadj.symm.reachable.trans h, fun h ↦ hadj.reachable.trans h⟩ :
            (T.G.deleteEdges {s(q, p)}).Reachable a q ↔
              (T.G.deleteEdges {s(q, p)}).Reachable b q) |>.trans (hiff b))
        simp only [Changed, Sym2.lift_mk] at hch
        exact hch hab
    unfold parsimonyScore charLength
    exact le_trans (Nat.sInf_le ⟨σ, hext, rfl⟩) (by simpa using hle)
  · -- a taxon on each side forces a change on the path between their leaves
    have hT := isBinaryPhylogeneticTree_of_unrooted T
    obtain ⟨x, hx⟩ : (edgeSide T p q).Nonempty := by
      rw [edgeSide_eq_side T hpq]
      exact side_nonempty hT hpq.symm
    obtain ⟨y, hy⟩ : (edgeSide T q p).Nonempty := by
      rw [edgeSide_eq_side T hpq.symm]
      exact side_nonempty hT hpq
    have hy' : y ∉ edgeSide T p q := by
      rw [← Finset.mem_compl, compl_edgeSide T hpq]
      exact hy
    exact one_le_parsimonyScore T (x := x) (y := y) (by simp [hx, hy'])

/-- **The characters of score one induce exactly the splits.** For an unrooted binary phylogenetic
tree $T$ on a finite set $X$ of taxa, the sets of taxa in state $\mathrm{true}$ of the binary
characters of parsimony score $1$ are exactly the sides of the edges of $T$, that is, the splits of
$T$ (`edgeSplits`).

Source: [M. Wilde and M. Fischer, *A complete characterization of pairs of binary phylogenetic
trees with identical $A_k$-alignments* (§2.1, p. 3)][wilde2025characterization]
(not read; unverified). -/
theorem image_charSplit_alignment_one [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X) :
    (alignment T 1).image charSplit = edgeSplits T := by
  ext A
  constructor
  · intro hA
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hA
    exact charSplit_mem_edgeSplits_of_mem_alignment_one hf
  · intro hA
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hA
    have hadj : T.G.Adj p q := (Finset.mem_filter.mp hpq).2
    refine Finset.mem_image.mpr ⟨fun x ↦ decide (x ∈ edgeSide T p q), ?_, ?_⟩
    · simp only [alignment, Finset.mem_filter, Finset.mem_univ, true_and]
      exact parsimonyScore_edgeSide T hadj
    · ext x
      simp [charSplit]

end Domains.Biology.Phylogenetics.ParsimonyAlignments
