/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.NeighborJoining
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
public import Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted

/-!
# Matrix representation with parsimony

Matrix representation with parsimony (MRP) codes each nontrivial split of each tree of a profile
as a binary character and returns the most parsimonious trees for these characters: the
phylogenetic trees on the taxa, non-binary ones included, of least total parsimony score. This
module gives the two notions of that definition that live on a tree given as a graph with its
taxa placed at vertices:

* `graphSplits`: the nontrivial splits of such a tree, read from its edges with
  `Cslib.Bioinformatics.Phylogenetics.NeighborJoining.side`; when the graph is a tree they form a
  tree in the split representation
  `Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted.UnrootedTree`
  (`isTreeSplits_graphSplits`);
* `mrpScore`: the total parsimony score of the binary characters of the splits of a profile, with
  the parsimony score
  `WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted.charLength` (the least
  number of edges whose ends get different states, over the extensions of a character to all
  vertices).

The statements that MRP is not monotonic and not non-contradictory, over the unrooted
phylogenetic trees
`WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted.UnrootedPhyloTree`, are in
`WantedExt.Biology.Phylogenetics.MatrixRepresentationParsimonyWanted`.

## Main results

* `isTreeSplits_graphSplits`: the nontrivial splits of a tree given as a graph are the split set
  of an unrooted tree.
* `charLength_not`: a binary character and the character with the two states exchanged have the
  same parsimony score.

## References

* [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction of consensus
  methods and supertree methods*][fischer2025monotonicity]
-/

public section

namespace Domains.Biology.Phylogenetics.MatrixRepresentationParsimony

open Finset
open Cslib.Bioinformatics.Phylogenetics.NeighborJoining (side side_swap side_compat)
open Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted
  (UnrootedTree IsTreeSplits isTreeSplits_iff)
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
  (charLength changeNumber Changed)

/-! ### Splits of a tree given as a graph -/

section Splits

variable {α : Type} [Fintype α] [DecidableEq α] {V : Type*}

/-- **The nontrivial splits of a tree given as a graph.** For a finite set of taxa $\alpha$, a
graph $G$ on a set of vertices $V$ and a placement $\ell : \alpha \to V$ of the taxa at vertices,
the sets $A \subseteq \alpha$ with at least two taxa and at least two taxa outside them that are
the side of an edge $\{a, b\}$ of $G$ at $a$: the taxa whose vertex is joined to $a$ by a path of
$G$ that avoids the edge $\{a, b\}$.

Source: introduced here, for the set $\Sigma^*(T)$ of nontrivial splits induced by the edges of a
phylogenetic $X$-tree $T$ in [M. Fischer and M. Hendriksen, *A survey of the monotonicity and
non-contradiction of consensus methods and supertree methods* (§2.1, p. 3)
][fischer2025monotonicity], with each split $A \mid X \setminus A$ given by both of its sides. -/
noncomputable def graphSplits (G : SimpleGraph V) (ℓ : α → V) : Finset (Finset α) := by
  classical
  exact univ.filter fun A => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card ∧ ∃ a b, G.Adj a b ∧ side G ℓ a b = A

-- `graphSplits`, unfolded.
theorem mem_graphSplits {G : SimpleGraph V} {ℓ : α → V} {A : Finset α} :
    A ∈ graphSplits G ℓ ↔ 2 ≤ A.card ∧ 2 ≤ Aᶜ.card ∧ ∃ a b, G.Adj a b ∧ side G ℓ a b = A := by
  classical
  unfold graphSplits
  simp

/-- **The nontrivial splits of a tree given as a graph form an unrooted tree.** For a finite set of
taxa $\alpha$, a tree $G$ (a connected graph without cycles) on a set of vertices $V$ and a
placement $\ell : \alpha \to V$ of the taxa at vertices, the nontrivial splits read from the edges
of $G$ contain the complement of each of their sides, have at least two taxa on each side, and are
pairwise compatible.

Source: derived here. -/
theorem isTreeSplits_graphSplits {G : SimpleGraph V} (hG : G.IsTree) (ℓ : α → V) :
    IsTreeSplits (graphSplits G ℓ) := by
  have hswap : ∀ {a b : V}, G.Adj a b → side G ℓ b a = (side G ℓ a b)ᶜ := fun hab => by
    rw [side_swap hG hab, compl_eq_univ_sdiff]
  refine isTreeSplits_iff.mpr ⟨fun A hA => ?_, fun A hA => ?_, fun A hA B hB => ?_⟩
  · obtain ⟨h1, h2, a, b, hab, rfl⟩ := mem_graphSplits.mp hA
    exact mem_graphSplits.mpr ⟨h2, by rwa [compl_compl], b, a, hab.symm, hswap hab⟩
  · obtain ⟨h1, h2, -⟩ := mem_graphSplits.mp hA
    exact ⟨h1, h2⟩
  · obtain ⟨-, -, a, b, hab, rfl⟩ := mem_graphSplits.mp hA
    obtain ⟨-, -, c, e, hce, rfl⟩ := mem_graphSplits.mp hB
    have h := side_compat (ι := ℓ) hG hab hce
    rw [hswap hab, hswap hce] at h
    rcases h with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (disjoint_of_subset_left h disjoint_compl_right)))
    · exact Or.inr (Or.inr (Or.inl (disjoint_of_subset_left h disjoint_compl_left)))
    · exact Or.inr (Or.inl (disjoint_of_subset_left h disjoint_compl_right))
    · exact Or.inl (disjoint_of_subset_left h disjoint_compl_left)

end Splits

/-! ### Parsimony scores -/

section Parsimony

private theorem changeNumber_not {V : Type} [Fintype V] (G : SimpleGraph V) (σ : V → Bool) :
    changeNumber G (fun v => !σ v) = changeNumber G σ := by
  classical
  unfold changeNumber
  congr 1
  refine filter_congr fun e _ => ?_
  induction e using Sym2.ind with
  | mk u v => simp [Changed]

/-- **Exchanging the two states keeps the parsimony score.** For a graph $G$ on a finite set of
vertices $V$, a placement $\ell : X \to V$ of a set of taxa $X$ at vertices and a binary character
$\chi$ on $X$, the parsimony score of the character $x \mapsto \lnot \chi(x)$ on $(G, \ell)$, the
least number of edges whose ends get different states over the extensions of the character to all
vertices, equals that of $\chi$.

Source: derived here; [M. Fischer and M. Hendriksen, *A survey of the monotonicity and
non-contradiction of consensus methods and supertree methods* (§2.1, p. 3)
][fischer2025monotonicity] considers a binary character and the one with the roles of $0$ and $1$
interchanged as the same character. -/
theorem charLength_not {X V : Type} [Fintype V] (G : SimpleGraph V) (ℓ : X → V) (χ : X → Bool) :
    charLength G ℓ (fun x => !χ x) = charLength G ℓ χ := by
  unfold charLength
  congr 1
  ext c
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨fun v => !σ v, fun x => ?_, changeNumber_not G σ⟩
    have := hσ x
    simp only at this ⊢
    rw [this, Bool.not_not]
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨fun v => !σ v, fun x => ?_, changeNumber_not G σ⟩
    have := hσ x
    simp only at this ⊢
    rw [this]

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Parsimony score of the matrix representation of a profile.** For a finite set of taxa
$\alpha$, a profile $(T_i)_{i \in \iota}$ of unrooted phylogenetic trees on $\alpha$ (each
represented by its nontrivial splits, both sides stored) indexed by a finite set $\iota$, a graph
$G$ on a finite set of vertices and a placement $\ell$ of the taxa at vertices, the sum, over the
trees $T_i$ and the sides $A$ of their nontrivial splits, of the parsimony scores on $(G, \ell)$ of
the binary characters $x \mapsto [x \in A]$. Each split $A \mid \alpha \setminus A$ of each tree
contributes both of its codings, $A$ and $\alpha \setminus A$.

Source: introduced here, for the parsimony score $ps(\mathcal B(\mathcal P), T)$ of the multiset
$\mathcal B(\mathcal P)$ of the nontrivial binary characters of the trees of a profile
$\mathcal P$ in [M. Fischer and M. Hendriksen, *A survey of the monotonicity and non-contradiction
of consensus methods and supertree methods* (§2.3, p. 6)][fischer2025monotonicity], whose trees of
least score are the MRP trees of $\mathcal P$. -/
noncomputable def mrpScore {ι : Type*} [Fintype ι] (P : ι → UnrootedTree α) {V : Type}
    [Fintype V] (G : SimpleGraph V) (ℓ : α → V) : ℕ :=
  ∑ i, ∑ A ∈ (P i).1, charLength G ℓ (fun x => decide (x ∈ A))

-- `mrpScore`, unfolded.
theorem mrpScore_def {ι : Type*} [Fintype ι] (P : ι → UnrootedTree α) {V : Type} [Fintype V]
    (G : SimpleGraph V) (ℓ : α → V) :
    mrpScore P G ℓ = ∑ i, ∑ A ∈ (P i).1, charLength G ℓ (fun x => decide (x ∈ A)) := by
  rw [mrpScore]

end Parsimony

end Domains.Biology.Phylogenetics.MatrixRepresentationParsimony
