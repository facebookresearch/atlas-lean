/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness
import all Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
import Domains.Biology.ComputationalBiology.TBRDistanceShared
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Fixing taxon traceability

A collection $Y_1, \dots, Y_k$ of subsets of a finite set $X$ of taxa (the taxa sampled for $k$
loci) is phylogenetically decisive if the induced subtrees $T|_{Y_1}, \dots, T|_{Y_k}$ determine
each binary phylogenetic $X$-tree $T$ (`TaxonCoverageDecisiveness.IsDecisive`). A set of $c$ taxa
that no $Y_j$ contains is a cross $c$-tuple (`IsCrossTuple`). A taxon $x$ outside a cross tuple $C$
is a fixing taxon of $C$ (`IsFixingTaxon`) if every set obtained from $C$ by trading one of its
taxa for $x$ lies in some $Y_j$. Cross tuples whose traded sets are covered, have fixing taxa, or
end a chain of tuples resolved one after another (`IsFixingTaxonChain`) are fixing taxon resolvable
(`IsFixingTaxonResolvable`), and a collection all of whose cross $c$-tuples are resolvable is
fixing taxon $c$-traceable (`IsFixingTaxonTraceable`); `coveredTuples` collects the $c$-element
sets that some $Y_j$ contains. The definitions are stated for every $c$; the results on
decisiveness are for $c = 4$.

## Main results

- `displaysQuartet_iff_of_isFixingTaxon`: if a set $C$ that no $Y_j$ contains, such as a cross
  quadruple, has a fixing taxon, then any two binary trees with the same induced subtrees on every
  $Y_j$ display the same quartets on any four distinct taxa of $C$.
- `isDecisive_of_isFixingTaxonTraceable`: a fixing taxon traceable collection (the case $c = 4$)
  is phylogenetically decisive.
- `isDecisive_of_forall_not_isCrossTuple`: a collection with no cross quadruple is phylogenetically
  decisive.
- `isFixingTaxonTraceable_of_choose_add_le`: if $X$ has $n$ taxa and at least
  $\binom{n}{c} - n + c$ of its $c$-element subsets lie in some $Y_j$, then the collection is
  fixing taxon $c$-traceable; `isFixingTaxonTraceable_and_isDecisive_of_choose_le`: for $c = 4$
  it is then fixing taxon traceable; it is moreover phylogenetically decisive.
- `isFixingTaxonTraceable_of_forall_mem`: a collection covering every $c$-element set that
  contains a fixed taxon $t$ is fixing taxon $c$-traceable;
  `exists_isFixingTaxonTraceable_card_eq`: for $1 \le c \le n$, some fixing taxon
  $c$-traceable collection consists of exactly $\binom{n-1}{c-1}$ distinct $c$-element sets.
- `choose_le_card_coveredTuples_of_isFixingTaxonTraceable`: for $1 \le c \le n$, a fixing taxon
  $c$-traceable collection covers at least $\binom{n-1}{c-1}$ of the $c$-element subsets of $X$;
  `choose_le_of_isFixingTaxonTraceable`: for $1 \le c \le n$, a fixing taxon $c$-traceable
  collection of $k$ sets of $c$ taxa has $k \ge \binom{n-1}{c-1}$.

## Notes

The running time of deciding fixing taxon $c$-traceability, the bounds on the least number of
quadruples of a phylogenetically decisive collection, the comparison of the two properties below
the lower bound, and a decisive collection with many quadruples but without fixing taxon
traceability are target statements in
`WantedExt.Biology.Phylogenetics.FixingTaxonTraceabilityWanted`.

## References

- [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability: Introducing a
  class of phylogenetically decisive collections of taxon sets* (Definitions 2.1, 2.2, 3.2 and
  3.7, Propositions 3.1 and 3.4, Theorems 3.9, 3.15 and 3.16, Corollaries 3.18 and
  3.21)][fischer2025perfect].
-/

namespace Domains.Biology.Phylogenetics.FixingTaxonTraceability

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted (RestrictionsAgree)
open Finset

@[expose] public section

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Cross tuples, fixing taxa and traceability -/

/-- **Cross tuples of a collection of taxon sets.** Let $X$ be a finite set of taxa and
$Y_1, \dots, Y_k$ subsets of $X$, the taxa sampled for $k$ loci. A set $C \subseteq X$ of $c$ taxa
is a cross $c$-tuple of the collection when it lies in none of $Y_1, \dots, Y_k$. Cross
$4$-tuples are the cross quadruples.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Definition 2.2)][fischer2025perfect], stated there for $k \ge 1$.
-/
def IsCrossTuple {k : ℕ} (Y : Fin k → Finset X) (c : ℕ) (C : Finset X) : Prop :=
  C.card = c ∧ ∀ j, ¬ C ⊆ Y j

/-- **Fixing taxa of a cross tuple.** Let $X$ be a finite set of taxa and $Y_1, \dots, Y_k$
subsets of $X$. For a set $C \subseteq X$ of taxa, a fixing taxon of $C$ is a taxon $x$ such that
$C$ is contained in none of the $Y_j$, $x \notin C$, and, for each $y \in C$, the set
$(C \setminus \{y\}) \cup \{x\}$, which trades $y$ for $x$, is contained in some $Y_j$.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Definition 3.2)][fischer2025perfect].
-/
def IsFixingTaxon {k : ℕ} (Y : Fin k → Finset X) (C : Finset X) (x : X) : Prop :=
  (∀ j, ¬ C ⊆ Y j) ∧ x ∉ C ∧ ∀ y ∈ C, ∃ j, insert x (C.erase y) ⊆ Y j

/-- **Chains of tuples resolved one after another.** Let $X$ be a finite set of taxa,
$Y_1, \dots, Y_k$ subsets of $X$ and $c$ a natural number. A finite sequence $C'_1, \dots, C'_l$ of
$c$-element subsets of $X$ is a fixing taxon chain when each $C'_i$ has a fixing taxon with respect
to the enlarged collection $Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$: no member of that collection
contains $C'_i$, and some taxon $x \notin C'_i$ is such that, for each $y \in C'_i$, the set
$(C'_i \setminus \{y\}) \cup \{x\}$ is contained in a member of it. When $C'_i$ is examined, the
earlier sets $C'_1, \dots, C'_{i-1}$ count as resolved.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Definition 3.7, condition 3, and Definition 3.2)][fischer2025perfect], where such sequences, of
length at least two, enter the definition of fixing taxon resolvability. -/
def IsFixingTaxonChain {k : ℕ} (Y : Fin k → Finset X) (c : ℕ) (L : List (Finset X)) : Prop :=
  ∀ (i : ℕ) (hi : i < L.length), L[i].card = c ∧
    ∃ x, IsFixingTaxon (Fin.append Y fun m : Fin i => L[m.1]'(m.2.trans hi)) L[i] x

/-- **Fixing taxon resolvable cross tuples.** Let $X$ be a finite set of taxa and
$Y_1, \dots, Y_k$ subsets of $X$. A cross $c$-tuple $C$, a set of $c$ taxa contained in no $Y_j$, is
fixing taxon resolvable when some taxon $x \notin C$ makes each of the $c$ sets
$C_y = (C \setminus \{y\}) \cup \{x\}$, $y \in C$, satisfy one of three conditions:
(1) $C_y$ fails to be a cross $c$-tuple, that is, some $Y_j$ contains it; (2) $C_y$ is a cross
$c$-tuple with a fixing taxon: some taxon $z \notin C_y$ such that, for each $w \in C_y$, the set
$(C_y \setminus \{w\}) \cup \{z\}$ is contained in some $Y_j$; (3) $C_y$ is a cross $c$-tuple and
the last member of a fixing taxon chain $C'_1, \dots, C'_l$ with $l \ge 2$, a sequence of
$c$-element subsets of $X$ in which each $C'_i$ is contained in none of
$Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$ such that, for each
$w \in C'_i$, the set $(C'_i \setminus \{w\}) \cup \{x_i\}$ is contained in one of these sets.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Definition 3.7)][fischer2025perfect], stated there for $c \ge 1$.
-/
def IsFixingTaxonResolvable {k : ℕ} (Y : Fin k → Finset X) (c : ℕ) (C : Finset X) : Prop :=
  IsCrossTuple Y c C ∧ ∃ x ∉ C, ∀ y ∈ C,
    ¬ IsCrossTuple Y c (insert x (C.erase y)) ∨ (∃ z, IsFixingTaxon Y (insert x (C.erase y)) z) ∨
      (IsCrossTuple Y c (insert x (C.erase y)) ∧ ∃ L : List (Finset X), 2 ≤ L.length ∧
        IsFixingTaxonChain Y c L ∧ L.getLast? = some (insert x (C.erase y)))

/-- **Fixing taxon $c$-traceability.** Let $X$ be a finite set of taxa, $Y_1, \dots, Y_k$ subsets of
$X$ and $c$ a natural number. A cross $c$-tuple is a set of $c$ taxa contained in no $Y_j$. The
collection is fixing taxon $c$-traceable when every cross $c$-tuple $C$ is fixing taxon resolvable:
some taxon $x \notin C$ makes each of the sets $C_y = (C \setminus \{y\}) \cup \{x\}$, $y \in C$,
either lie in some $Y_j$, or have a fixing taxon $z \notin C_y$ (each set
$(C_y \setminus \{w\}) \cup \{z\}$, $w \in C_y$, lies in some $Y_j$), or be the last member of a
sequence $C'_1, \dots, C'_l$ ($l \ge 2$) of $c$-element sets in which each $C'_i$ lies in none of
$Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$ such that each set
$(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets. For $c = 4$ the
collection is called fixing taxon traceable.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Definition 3.7)][fischer2025perfect], stated there for $c \ge 1$.
-/
def IsFixingTaxonTraceable {k : ℕ} (Y : Fin k → Finset X) (c : ℕ) : Prop :=
  ∀ C : Finset X, IsCrossTuple Y c C → IsFixingTaxonResolvable Y c C

/-- **The covered sets of a given size.** Let $X$ be a finite set of taxa and $Y_1, \dots, Y_k$
subsets of $X$. For a natural number $c$, this is the family of the $c$-element subsets of $X$
that are contained in at least one $Y_j$.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 3.15)][fischer2025perfect], where the number of these sets is the number of
$c$-tuples contained in members of the collection. -/
def coveredTuples {k : ℕ} (Y : Fin k → Finset X) (c : ℕ) : Finset (Finset X) :=
  (univ.powersetCard c).filter fun C => ∃ j, C ⊆ Y j

/-! ### Quartets through a fixing taxon -/

omit [Fintype X] [DecidableEq X] in
-- Four distinct taxa.
private theorem nodup_four {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

omit [Fintype X] in
-- Trading a taxon of `C` for a taxon outside `C` keeps the size.
private theorem card_insert_erase {C : Finset X} {x y : X} (hx : x ∉ C) (hy : y ∈ C) :
    (insert x (C.erase y)).card = C.card := by
  rw [card_insert_of_notMem fun h => hx (mem_of_mem_erase h), card_erase_add_one hy]

-- Restrictions that agree on `Z` agree on every subset of `Z`.
private theorem restrictionsAgree_mono {T T' : UnrootedBinaryTree X} {Z W : Finset X}
    (h : RestrictionsAgree T T' Z) (hWZ : W ⊆ Z) : RestrictionsAgree T T' W :=
  fun a ha b hb c hc d hd => h a (hWZ ha) b (hWZ hb) c (hWZ hc) d (hWZ hd)

-- Trees with the same induced subtree on `Z` display the same quartets on `Z`, by the private
-- lemmas `agree_iff` and `displaysQuartet_iff_restrictedSplits` of `TaxonCoverageDecisiveness`.
private theorem restrictionsAgree_of_agree {T T' : UnrootedBinaryTree X} {Z : Finset X}
    (h : ∀ hZ : 2 ≤ Z.card, (induced T Z hZ).Iso (induced T' Z hZ)) :
    RestrictionsAgree T T' Z := by
  intro a ha b hb c hc d hd _
  rw [displaysQuartet_iff_restrictedSplits T ha hb hc hd,
    displaysQuartet_iff_restrictedSplits T' ha hb hc hd, (agree_iff T T' Z).1 h]

-- A tree displays `ab|cd` exactly when it displays `xb|cd` and `ax|cd`, or `ab|xd` and `ab|cx`:
-- two splits holding `x` and missing `c` (or holding `a` and missing `x`) are nested. With
-- `x ∉ C`, this makes the quartets on four taxa of `C` depend only on the quartets on the sets that
-- trade one taxon of `C` for `x`; the source instead uses that every collection of four quadruples
-- on five taxa is decisive (its Theorem 2.4).
private theorem displaysQuartet_iff_through (T : UnrootedBinaryTree X) (a b c d x : X) :
    DisplaysQuartet T a b c d ↔
      DisplaysQuartet T x b c d ∧ DisplaysQuartet T a x c d ∨
        DisplaysQuartet T a b x d ∧ DisplaysQuartet T a b c x := by
  constructor
  · rintro ⟨A, hA, ha, hb, hc, hd⟩
    by_cases hx : x ∈ A
    · exact Or.inl ⟨⟨A, hA, hx, hb, hc, hd⟩, A, hA, ha, hx, hc, hd⟩
    · exact Or.inr ⟨⟨A, hA, ha, hb, hx, hd⟩, A, hA, ha, hb, hc, hx⟩
  · rintro (⟨⟨A, hA, hxA, hbA, hcA, hdA⟩, B, hB, haB, hxB, hcB, hdB⟩ |
      ⟨⟨A, hA, haA, hbA, hxA, hdA⟩, B, hB, haB, hbB, hcB, hxB⟩)
    · rcases compatible_of_mem_edgeSplits hA hB with h | h | h | h
      · exact absurd hxB (disjoint_left.1 h hxA)
      · exact ⟨B, hB, haB, by_contra fun hb => disjoint_left.1 h hbA (mem_compl.2 hb), hcB, hdB⟩
      · exact ⟨A, hA, by_contra fun ha => disjoint_left.1 h (mem_compl.2 ha) haB, hbA, hcA, hdA⟩
      · exact absurd (mem_compl.2 hcB) (disjoint_left.1 h (mem_compl.2 hcA))
    · rcases compatible_of_mem_edgeSplits hA hB with h | h | h | h
      · exact absurd haB (disjoint_left.1 h haA)
      · exact ⟨A, hA, haA, hbA, fun hc => disjoint_left.1 h hc (mem_compl.2 hcB), hdA⟩
      · exact ⟨B, hB, haB, hbB, hcB, fun hd => disjoint_left.1 h (mem_compl.2 hdA) hd⟩
      · exact absurd (mem_compl.2 hxB) (disjoint_left.1 h (mem_compl.2 hxA))

-- For `x ∉ C`, the quartets on four distinct taxa of `C` are fixed by those on the sets that
-- trade one taxon of `C` for `x`.
private theorem restrictionsAgree_of_swaps {T T' : UnrootedBinaryTree X} {C : Finset X} {x : X}
    (hx : x ∉ C) (h : ∀ y ∈ C, RestrictionsAgree T T' (insert x (C.erase y))) :
    RestrictionsAgree T T' C := by
  intro a ha b hb c hc d hd hnd
  have hab : a ≠ b := fun h => by subst h; simp at hnd
  have hac : a ≠ c := fun h => by subst h; simp at hnd
  have had : a ≠ d := fun h => by subst h; simp at hnd
  have hbc : b ≠ c := fun h => by subst h; simp at hnd
  have hbd : b ≠ d := fun h => by subst h; simp at hnd
  have hcd : c ≠ d := fun h => by subst h; simp at hnd
  have hxa : x ≠ a := fun h => hx (h ▸ ha)
  have hxb : x ≠ b := fun h => hx (h ▸ hb)
  have hxc : x ≠ c := fun h => hx (h ▸ hc)
  have hxd : x ≠ d := fun h => hx (h ▸ hd)
  have hmem : ∀ y p, p ∈ C → p ≠ y → p ∈ insert x (C.erase y) := fun y p hp hpy =>
    mem_insert_of_mem (mem_erase.2 ⟨hpy, hp⟩)
  have hself : ∀ y, x ∈ insert x (C.erase y) := fun y => mem_insert_self x _
  rw [displaysQuartet_iff_through T a b c d x, displaysQuartet_iff_through T' a b c d x,
    h a ha x (hself a) b (hmem a b hb hab.symm) c (hmem a c hc hac.symm) d (hmem a d hd had.symm)
      (nodup_four hxb hxc hxd hbc hbd hcd),
    h b hb a (hmem b a ha hab) x (hself b) c (hmem b c hc hbc.symm) d (hmem b d hd hbd.symm)
      (nodup_four hxa.symm hac had hxc hxd hcd),
    h c hc a (hmem c a ha hac) b (hmem c b hb hbc) x (hself c) d (hmem c d hd hcd.symm)
      (nodup_four hab hxa.symm had hxb.symm hbd hxd),
    h d hd a (hmem d a ha had) b (hmem d b hb hbd) c (hmem d c hc hcd) x (hself d)
      (nodup_four hab hac hxa.symm hbc hxb.symm hxc.symm)]

/-- **A fixing taxon resolves a cross tuple.** Let $X$ be a finite set of taxa and
$Y_1, \dots, Y_k$ subsets of $X$. A binary phylogenetic $X$-tree is a finite tree whose leaves, the
vertices of degree $1$, are labelled bijectively by $X$ and whose other vertices have degree $3$;
two such trees are equal when a graph isomorphism maps each leaf to the leaf with the same label.
Removing an edge splits the taxa into two sides, a split of the tree, and the tree displays the
quartet $ab|cd$ when one of its splits has $a$ and $b$ on one side and $c$ and $d$ on the other.
For $Y \subseteq X$ with at least two taxa, the induced subtree $T|_Y$ is the binary phylogenetic
$Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits $A$, $X \setminus A$
of $T$ with both parts nonempty; for fewer than two taxa, $T|_Y = T'|_Y$ holds for all $T$ and
$T'$. Let $C$ be a set of taxa contained in no $Y_j$, and let $x \notin C$ be a fixing taxon of
$C$: for each $y \in C$ the set $(C \setminus \{y\}) \cup \{x\}$ is contained in some $Y_j$. If $T$
and $T'$ are binary phylogenetic $X$-trees with $T|_{Y_j} = T'|_{Y_j}$ for every $j$, then for any
four distinct taxa $a, b, c, d$ of $C$, $T$ displays $ab|cd$ if and only if $T'$ displays $ab|cd$.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Proposition 3.4)][fischer2025perfect], stated there for a cross quadruple on $n \ge 5$ taxa, with
$T|_Y$ obtained from $T$ by deleting the taxa outside $Y$ and suppressing the vertices of degree
two; the statement for sets of any size is derived here. -/
theorem displaysQuartet_iff_of_isFixingTaxon {k : ℕ} {Y : Fin k → Finset X} {C : Finset X}
    {x : X} (hx : IsFixingTaxon Y C x) {T T' : UnrootedBinaryTree X}
    (hTT' : ∀ j, ∀ h : 2 ≤ (Y j).card, (induced T (Y j) h).Iso (induced T' (Y j) h))
    {a b c d : X} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (hnd : [a, b, c, d].Nodup) : DisplaysQuartet T a b c d ↔ DisplaysQuartet T' a b c d :=
  restrictionsAgree_of_swaps hx.2.1 (fun y hy =>
    let ⟨j, hj⟩ := hx.2.2 y hy
    restrictionsAgree_mono (restrictionsAgree_of_agree (hTT' j)) hj) a ha b hb c hc d hd hnd

/-! ### Fixing taxon traceability and decisiveness -/

-- The members of a fixing taxon chain get the same quartets from all trees with the same induced
-- subtrees on every `Y j`.
private theorem restrictionsAgree_of_isFixingTaxonChain {k : ℕ} {Y : Fin k → Finset X} {c : ℕ}
    {T T' : UnrootedBinaryTree X} (hY : ∀ j, RestrictionsAgree T T' (Y j))
    {L : List (Finset X)} (hL : IsFixingTaxonChain Y c L) (i : ℕ) (hi : i < L.length) :
    RestrictionsAgree T T' L[i] := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    obtain ⟨-, x, -, hxL, hx⟩ := hL i hi
    refine restrictionsAgree_of_swaps hxL fun y hy => ?_
    obtain ⟨j, hj⟩ := hx y hy
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left] at hj
      exact restrictionsAgree_mono (hY j) hj
    | right m =>
      rw [Fin.append_right] at hj
      exact restrictionsAgree_mono (ih m.1 m.2 (m.2.trans hi)) hj

-- A fixing taxon resolvable cross tuple gets the same quartets from all trees with the same
-- induced subtrees on every `Y j`.
private theorem restrictionsAgree_of_isFixingTaxonResolvable {k : ℕ} {Y : Fin k → Finset X}
    {c : ℕ} {T T' : UnrootedBinaryTree X} (hY : ∀ j, RestrictionsAgree T T' (Y j))
    {C : Finset X} (hC : IsFixingTaxonResolvable Y c C) : RestrictionsAgree T T' C := by
  obtain ⟨⟨hcard, -⟩, x, hxC, hres⟩ := hC
  refine restrictionsAgree_of_swaps hxC fun y hy => ?_
  rcases hres y hy with hD | ⟨z, -, hzD, hz⟩ | ⟨-, L, -, hL, hlast⟩
  · obtain ⟨j, hj⟩ : ∃ j, insert x (C.erase y) ⊆ Y j := by
      by_contra hno
      exact hD ⟨by rw [card_insert_erase hxC hy, hcard], fun j hj => hno ⟨j, hj⟩⟩
    exact restrictionsAgree_mono (hY j) hj
  · exact restrictionsAgree_of_swaps hzD fun w hw =>
      let ⟨j, hj⟩ := hz w hw
      restrictionsAgree_mono (hY j) hj
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hlast
    obtain ⟨h, hD⟩ := hlast
    exact hD ▸ restrictionsAgree_of_isFixingTaxonChain hY hL _ h

-- In a fixing taxon `c`-traceable collection, every set of `c` taxa gets the same quartets from
-- all trees with the same induced subtrees on every `Y j`.
private theorem restrictionsAgree_of_isFixingTaxonTraceable {k : ℕ} {Y : Fin k → Finset X}
    {c : ℕ} (hY : IsFixingTaxonTraceable Y c) {T T' : UnrootedBinaryTree X}
    (hTT' : ∀ j, RestrictionsAgree T T' (Y j)) {q : Finset X} (hq : q.card = c) :
    RestrictionsAgree T T' q := by
  by_cases hcov : ∃ j, q ⊆ Y j
  · obtain ⟨j, hj⟩ := hcov
    exact restrictionsAgree_mono (hTT' j) hj
  · exact restrictionsAgree_of_isFixingTaxonResolvable hTT'
      (hY q ⟨hq, fun j hj => hcov ⟨j, hj⟩⟩)

-- Trees displaying the same quartets on a set `q` of four taxa induce the same resolutions of `q`.
private theorem induces_iff_of_restrictionsAgree {T T' : UnrootedBinaryTree X} {q : Finset X}
    (hq : q.card = 4) (h : RestrictionsAgree T T' q) {ρ : Finset (Finset X)}
    (hρ : ρ ∈ resolutions q) : Induces T q ρ ↔ Induces T' q ρ := by
  obtain ⟨S, hS, rfl⟩ := mem_image.1 hρ
  obtain ⟨hSq, hS2⟩ := mem_powersetCard.1 hS
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hS2
  obtain ⟨c, d, hcd, hcdq⟩ := card_eq_two.1 (by rw [card_sdiff_of_subset hSq, hq, hS2])
  have hc := mem_sdiff.1 (hcdq ▸ mem_insert_self c {d})
  have hd := mem_sdiff.1 (hcdq ▸ mem_insert_of_mem (mem_singleton_self d))
  have ha : a ∈ q := hSq (mem_insert_self a {b})
  have hb : b ∈ q := hSq (mem_insert_of_mem (mem_singleton_self b))
  have hca : c ≠ a := fun h => hc.2 (by simp [h])
  have hcb : c ≠ b := fun h => hc.2 (by simp [h])
  have hda : d ≠ a := fun h => hd.2 (by simp [h])
  have hdb : d ≠ b := fun h => hd.2 (by simp [h])
  have hq4 : q = {a, b, c, d} := by
    rw [← union_sdiff_of_subset hSq, hcdq]
    ext t
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  rw [hcdq, hq4, ← displaysQuartet_iff_induces T hca.symm hda.symm hcb.symm hdb.symm,
    ← displaysQuartet_iff_induces T' hca.symm hda.symm hcb.symm hdb.symm]
  exact h a ha b hb c hc.1 d hd.1 (nodup_four hab hca.symm hda.symm hcb.symm hdb.symm hcd)

omit [Fintype X] [DecidableEq X] in
-- A binary phylogenetic `X`-tree has a leaf, so `X` is nonempty: a finite tree whose vertices all
-- have degree three would have more edge ends than twice its edges.
private theorem nonempty_of_unrootedBinaryTree (T : UnrootedBinaryTree X) : Nonempty X := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  have h3 : ∀ v, T.G.degree v = 3 := fun v =>
    T.degree_eq_three v fun h => hX.elim (T.label.symm ⟨v, h⟩)
  have hsum := T.G.sum_degrees_eq_twice_card_edges
  have htree := T.isTree.card_edgeFinset
  simp only [h3, sum_const, card_univ, smul_eq_mul] at hsum
  omega

/-- **Fixing taxon traceable collections are phylogenetically decisive.** Let $X$ be a finite set of
taxa and $Y_1, \dots, Y_k$ subsets of $X$, the taxa sampled for $k$ loci. A binary phylogenetic
$X$-tree is a finite tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$
and whose other vertices have degree $3$; two such trees are equal when a graph isomorphism maps
each leaf to the leaf with the same label. Removing an edge splits the taxa into two sides, a split
of the tree. For $Y \subseteq X$ with at least two taxa, the induced subtree $T|_Y$ is the binary
phylogenetic $Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits $A$,
$X \setminus A$ of $T$ with both parts nonempty; for fewer than two taxa, $T|_Y = T'|_Y$ holds for
all $T$ and $T'$. The collection is phylogenetically decisive when any two binary phylogenetic
$X$-trees $T$ and $T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal.

A cross quadruple is a set of four taxa contained in no $Y_j$. The collection is fixing taxon
traceable when every cross quadruple $C$ is fixing taxon resolvable: some taxon $x \notin C$ makes
each of the four sets $C_y = (C \setminus \{y\}) \cup \{x\}$, $y \in C$, either lie in some $Y_j$,
or have a fixing taxon, a taxon $z \notin C_y$ such that each set
$(C_y \setminus \{w\}) \cup \{z\}$, $w \in C_y$, lies in some $Y_j$, or be the last member of a
sequence $C'_1, \dots, C'_l$ ($l \ge 2$) of sets of four taxa in which each $C'_i$ lies in none of
$Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$ such that each set
$(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets. If the collection is
fixing taxon traceable, then it is phylogenetically decisive.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 3.9; Definitions 2.1, 2.2, 3.2 and 3.7)][fischer2025perfect], where $T|_Y$ is obtained
from $T$ by deleting the taxa outside $Y$ and suppressing the vertices of degree two, described
here by its splits. -/
theorem isDecisive_of_isFixingTaxonTraceable {k : ℕ} {Y : Fin k → Finset X}
    (hY : IsFixingTaxonTraceable Y 4) : IsDecisive Y := by
  intro T T' hTT'
  have := nonempty_of_unrootedBinaryTree T
  refine iso_of_induces_iff fun q hq ρ hρ => ?_
  have hq4 : q.card = 4 := (mem_powersetCard.1 hq).2
  exact induces_iff_of_restrictionsAgree hq4 (restrictionsAgree_of_isFixingTaxonTraceable hY
    (fun j => restrictionsAgree_of_agree (hTT' j)) hq4) hρ

/-- **No cross quadruple implies phylogenetic decisiveness.** Let $X$ be a finite set of taxa and
$Y_1, \dots, Y_k$ subsets of $X$. A binary phylogenetic $X$-tree is a finite tree whose leaves, the
vertices of degree $1$, are labelled bijectively by $X$ and whose other vertices have degree $3$;
two such trees are equal when a graph isomorphism maps each leaf to the leaf with the same label.
Removing an edge splits the taxa into two sides, a split of the tree. For $Y \subseteq X$ with at
least two taxa, the induced subtree $T|_Y$ is the binary phylogenetic $Y$-tree whose splits are
the pairs $A \cap Y$, $Y \setminus A$ for the splits $A$, $X \setminus A$ of $T$ with both parts
nonempty; for fewer than two taxa, $T|_Y = T'|_Y$ holds for all $T$ and $T'$. The collection is
phylogenetically decisive when any two binary phylogenetic $X$-trees $T$ and $T'$ with
$T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. If the collection has no cross quadruple, that is,
if every set of four taxa is contained in some $Y_j$, then it is phylogenetically decisive.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Proposition 3.1)][fischer2025perfect], with $T|_Y$ obtained from $T$ by deleting the taxa
outside $Y$ and suppressing the vertices of degree two. -/
theorem isDecisive_of_forall_not_isCrossTuple {k : ℕ} {Y : Fin k → Finset X}
    (hY : ∀ C, ¬ IsCrossTuple Y 4 C) : IsDecisive Y :=
  isDecisive_of_isFixingTaxonTraceable fun C hC => absurd hC (hY C)

/-! ### Counting the covered sets -/

-- Every `c`-element subset of `X` is covered or a cross `c`-tuple.
private theorem card_coveredTuples_add {k : ℕ} (Y : Fin k → Finset X) (c : ℕ) :
    (coveredTuples Y c).card + ((univ.powersetCard c).filter fun C => ¬ ∃ j, C ⊆ Y j).card =
      (Fintype.card X).choose c := by
  rw [coveredTuples, card_filter_add_card_filter_not, card_powersetCard, card_univ]

/-- **Many covered sets give fixing taxon $c$-traceability.** Let $X$ be a finite set of $n$ taxa,
$Y_1, \dots, Y_k$ subsets of $X$ and $c$ a natural number. A cross $c$-tuple is a set of $c$ taxa
contained in no $Y_j$. The collection is fixing taxon $c$-traceable when every cross $c$-tuple $C$
is fixing taxon resolvable: some taxon $x \notin C$ makes each of the sets
$C_y = (C \setminus \{y\}) \cup \{x\}$, $y \in C$, either lie in some $Y_j$, or have a fixing taxon
$z \notin C_y$ (each set $(C_y \setminus \{w\}) \cup \{z\}$, $w \in C_y$, lies in some $Y_j$), or be
the last member of a sequence $C'_1, \dots, C'_l$ ($l \ge 2$) of $c$-element sets in which each
$C'_i$ lies in none of $Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$
such that each set $(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets.
If at least $\binom{n}{c} - n + c$ of the $c$-element subsets of $X$ are contained in some $Y_j$,
then the collection is fixing taxon $c$-traceable. For $c > n$ no collection meets this
hypothesis.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 3.15)][fischer2025perfect], stated there for $n \ge c \ge 1$; the statement for all
$n$ and $c$ is derived here. -/
theorem isFixingTaxonTraceable_of_choose_add_le {k : ℕ} {Y : Fin k → Finset X} {c : ℕ}
    (h : (Fintype.card X).choose c + c ≤ (coveredTuples Y c).card + Fintype.card X) :
    IsFixingTaxonTraceable Y c := by
  set N := (univ.powersetCard c).filter fun C => ¬ ∃ j, C ⊆ Y j with hN
  have hcount := card_coveredTuples_add Y c
  rw [← hN] at hcount
  rintro C ⟨hC, hcross⟩
  have hCN : C ∈ N := mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ C, hC⟩,
    fun ⟨j, hj⟩ => hcross j hj⟩
  -- Some taxon outside `C` trades into covered sets only.
  have hfix : ∃ x ∉ C, ∀ y ∈ C, ∃ j, insert x (C.erase y) ⊆ Y j := by
    by_contra hno
    push Not at hno
    choose! g hgC hg using hno
    -- Trading `g x` for `x` gives distinct cross `c`-tuples other than `C`.
    have hmaps : Set.MapsTo (fun x => insert x (C.erase (g x))) (Cᶜ : Finset X) (N.erase C) := by
      intro x hx
      have hxC : x ∉ C := mem_compl.1 hx
      refine mem_erase.2 ⟨fun hEq => hxC (hEq ▸ mem_insert_self x _), mem_filter.2
        ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, fun ⟨j, hj⟩ => hg x hxC j hj⟩⟩
      rw [card_insert_erase hxC (hgC x hxC), hC]
    have hinj : Set.InjOn (fun x => insert x (C.erase (g x))) (Cᶜ : Finset X) := by
      intro x hx x' _ hEq
      have hEq : insert x (C.erase (g x)) = insert x' (C.erase (g x')) := hEq
      have hmem : x ∈ insert x' (C.erase (g x')) := hEq ▸ mem_insert_self x _
      rcases mem_insert.1 hmem with h | h
      · exact h
      · exact absurd (mem_of_mem_erase h) (mem_compl.1 hx)
    have hle := card_le_card_of_injOn _ hmaps hinj
    rw [card_compl, card_erase_of_mem hCN, hC] at hle
    have hpos : 0 < N.card := card_pos.2 ⟨C, hCN⟩
    omega
  obtain ⟨x, hxC, hx⟩ := hfix
  refine ⟨⟨hC, hcross⟩, x, hxC, fun y hy => Or.inl fun ⟨_, hD⟩ => ?_⟩
  obtain ⟨j, hj⟩ := hx y hy
  exact hD j hj

/-- **Many covered quadruples give both fixing taxon traceability and decisiveness.** Let $X$ be a
finite set of $n$ taxa and $Y_1, \dots, Y_k$ subsets of $X$. A binary phylogenetic $X$-tree is a
finite tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$ and whose
other vertices have degree $3$; two such trees are equal when a graph isomorphism maps each leaf to
the leaf with the same label. Removing an edge splits the taxa into two sides, a split of the
tree. For $Y \subseteq X$ with at least two taxa, the induced subtree $T|_Y$ is the binary
phylogenetic $Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits $A$,
$X \setminus A$ of $T$ with both parts nonempty; for fewer than two taxa, $T|_Y = T'|_Y$ holds for
all $T$ and $T'$. The collection is phylogenetically decisive when any two binary phylogenetic
$X$-trees $T$ and $T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. A cross quadruple is a
set of four taxa contained in no $Y_j$, and the collection is fixing taxon traceable when every
cross quadruple $C$ is fixing taxon resolvable: some taxon $x \notin C$ makes each of the sets
$C_y = (C \setminus \{y\}) \cup \{x\}$, $y \in C$, either lie in some $Y_j$, or have a fixing taxon
$z \notin C_y$ (each set $(C_y \setminus \{w\}) \cup \{z\}$, $w \in C_y$, lies in some $Y_j$), or be
the last member of a sequence $C'_1, \dots, C'_l$ ($l \ge 2$) of sets of four taxa in which each
$C'_i$ lies in none of $Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$
such that each set $(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets.
If at least $\binom{n}{4} - n + 4$ of the four-element subsets of $X$ are contained in some $Y_j$,
then the collection is fixing taxon traceable; it is moreover phylogenetically decisive.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 3.15 with $c = 4$, and Corollary 3.21, second statement)][fischer2025perfect], with
$T|_Y$ obtained from $T$ by deleting the taxa outside $Y$ and suppressing the vertices of degree
two. -/
theorem isFixingTaxonTraceable_and_isDecisive_of_choose_le {k : ℕ} {Y : Fin k → Finset X}
    (h : (Fintype.card X).choose 4 + 4 ≤ (coveredTuples Y 4).card + Fintype.card X) :
    IsFixingTaxonTraceable Y 4 ∧ IsDecisive Y :=
  ⟨isFixingTaxonTraceable_of_choose_add_le h,
    isDecisive_of_isFixingTaxonTraceable (isFixingTaxonTraceable_of_choose_add_le h)⟩

omit [Fintype X] in
/-- **Covering the sets through one taxon gives fixing taxon $c$-traceability.** Let $X$ be a finite
set of taxa, $Y_1, \dots, Y_k$ subsets of $X$ and $c$ a natural number. A cross $c$-tuple is a set
of $c$ taxa contained in no $Y_j$. The collection is fixing taxon $c$-traceable when every cross
$c$-tuple $C$ is fixing taxon resolvable: some taxon $x \notin C$ makes each of the sets
$C_y = (C \setminus \{y\}) \cup \{x\}$, $y \in C$, either lie in some $Y_j$, or have a fixing taxon
$z \notin C_y$ (each set $(C_y \setminus \{w\}) \cup \{z\}$, $w \in C_y$, lies in some $Y_j$), or be
the last member of a sequence $C'_1, \dots, C'_l$ ($l \ge 2$) of $c$-element sets in which each
$C'_i$ lies in none of $Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$
such that each set $(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets.
If $t$ is a taxon such that every $c$-element set of taxa containing $t$ lies in some $Y_j$, then
the collection is fixing taxon $c$-traceable. For $c = 0$ every collection meets this
hypothesis.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 3.16, first statement, and its proof)][fischer2025perfect], which takes the collection
of all $c$-element sets containing $t$, for $n \ge c \ge 1$; the statement for every collection
covering them, and for all $n$ and $c$, is derived here. -/
theorem isFixingTaxonTraceable_of_forall_mem {k : ℕ} {Y : Fin k → Finset X} {c : ℕ} (t : X)
    (h : ∀ D : Finset X, D.card = c → t ∈ D → ∃ j, D ⊆ Y j) : IsFixingTaxonTraceable Y c := by
  rintro C ⟨hC, hcross⟩
  have htC : t ∉ C := fun htC =>
    let ⟨j, hj⟩ := h C hC htC
    hcross j hj
  refine ⟨⟨hC, hcross⟩, t, htC, fun y hy => Or.inl fun ⟨_, hD⟩ => ?_⟩
  obtain ⟨j, hj⟩ := h (insert t (C.erase y)) (by rw [card_insert_erase htC hy, hC])
    (mem_insert_self t _)
  exact hD j hj

/-- **A fixing taxon traceable collection with $\binom{n-1}{c-1}$ sets.** Let $X$ be a finite set
of $n$ taxa and $c$ a natural number with $1 \le c \le n$. For a collection $Y_1, \dots, Y_k$ of
subsets of $X$, a cross $c$-tuple is a set of $c$ taxa contained in no $Y_j$, and the collection is
fixing taxon $c$-traceable when every cross $c$-tuple $C$ is fixing taxon resolvable: some taxon
$x \notin C$ makes each of the sets $C_y = (C \setminus \{y\}) \cup \{x\}$, $y \in C$, either lie
in some $Y_j$, or have a fixing taxon $z \notin C_y$ (each set $(C_y \setminus \{w\}) \cup \{z\}$,
$w \in C_y$, lies in some $Y_j$), or be the last member of a sequence $C'_1, \dots, C'_l$
($l \ge 2$) of $c$-element sets in which each $C'_i$ lies in none of
$Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$ such that each set
$(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets. Then some fixing
taxon $c$-traceable collection consists of exactly $k = \binom{n-1}{c-1}$ pairwise distinct
$c$-element subsets of $X$.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 3.16, first statement, and its proof)][fischer2025perfect], stated there for
$n \ge c \ge 1$. -/
theorem exists_isFixingTaxonTraceable_card_eq {c : ℕ} (hc : 1 ≤ c)
    (hcn : c ≤ Fintype.card X) :
    ∃ Y : Fin ((Fintype.card X - 1).choose (c - 1)) → Finset X,
      Function.Injective Y ∧ (∀ j, (Y j).card = c) ∧ IsFixingTaxonTraceable Y c := by
  obtain ⟨t⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  set A := (univ.powersetCard c).filter ({t} ⊆ ·) with hA
  have hcard : A.card = (Fintype.card X - 1).choose (c - 1) := by
    rw [hA, card_filter_powersetCard_subset {t} univ c (singleton_subset_iff.2 (mem_univ t))
      (by rw [card_singleton]; omega), card_singleton, card_univ]
  let e := equivFinOfCardEq hcard
  refine ⟨fun j => (e.symm j).1, fun j j' hjj' => e.symm.injective (Subtype.ext hjj'),
    fun j => (mem_powersetCard.1 (mem_filter.1 (e.symm j).2).1).2,
    isFixingTaxonTraceable_of_forall_mem t fun D hD htD => ⟨e ⟨D, ?_⟩, ?_⟩⟩
  · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ D, hD⟩, singleton_subset_iff.2 htD⟩
  · simp

/-! ### Covered sets needed for traceability -/

-- The lower bound: send a set `C` to the sum `bd C` of the indicator vectors of the sets
-- `C \ {y}`, `y ∈ C`, over the field with two elements. For `x ∉ C`, `bd C` is the sum of the
-- vectors of the `c` sets that trade one taxon of `C` for `x`, so resolved sets stay in the span of
-- the vectors of the covered sets, while the vectors of the sets containing a fixed taxon are
-- linearly independent. The source argues instead by induction over a graph on the `c`-sets.

-- The boundary of a set `C` over the field with two elements: the sum of the indicator vectors
-- of the sets `C \ {y}`, `y ∈ C`.
private def bd (C : Finset X) : Finset X → ZMod 2 :=
  ∑ y ∈ C, Pi.single (C.erase y) 1

omit [Fintype X] in
-- A sum over ordered pairs of distinct taxa of `C` of a symmetric function vanishes in
-- characteristic two.
private theorem sum_sum_erase_eq_zero (C : Finset X) (g : X → X → Finset X → ZMod 2)
    (hg : ∀ y z, g y z = g z y) : ∑ y ∈ C, ∑ z ∈ C.erase y, g y z = 0 := by
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ?_) (fun p hp _ h => ?_)
    (fun p hp => ?_) (fun p _ => rfl)
  · rw [hg p.2 p.1]
    exact funext fun D => CharTwo.add_self_eq_zero (g p.1 p.2 D)
  · obtain ⟨-, h2⟩ := mem_sigma.1 hp
    exact (mem_erase.1 h2).1 (congrArg Sigma.fst h)
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hp
    exact mem_sigma.2 ⟨(mem_erase.1 h2).2, mem_erase.2 ⟨Ne.symm (mem_erase.1 h2).1, h1⟩⟩

omit [Fintype X] in
-- For `x ∉ C`, the boundary of `C` is the sum of the boundaries of the sets that trade one taxon
-- of `C` for `x`.
private theorem bd_eq_sum {C : Finset X} {x : X} (hx : x ∉ C) :
    bd C = ∑ y ∈ C, bd (insert x (C.erase y)) := by
  have hstep : ∀ y ∈ C, bd (insert x (C.erase y)) = Pi.single (C.erase y) 1 +
      ∑ z ∈ C.erase y, Pi.single (insert x ((C.erase y).erase z)) 1 := by
    intro y _
    have hxy : x ∉ C.erase y := fun h => hx (mem_of_mem_erase h)
    rw [bd, sum_insert hxy, erase_insert hxy]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    rw [erase_insert_of_ne fun h => hxy (by rw [h]; exact hz)]
  rw [sum_congr rfl hstep, sum_add_distrib,
    sum_sum_erase_eq_zero C _ fun y z => by rw [erase_right_comm], add_zero]
  rfl

-- The span of the boundaries of the covered `c`-element sets.
private def coveredSpan {k : ℕ} (Y : Fin k → Finset X) (c : ℕ) :
    Submodule (ZMod 2) (Finset X → ZMod 2) :=
  Submodule.span (ZMod 2) (((coveredTuples Y c).image bd : Finset _) : Set (Finset X → ZMod 2))

private theorem bd_mem_of_subset {k : ℕ} {Y : Fin k → Finset X} {c : ℕ} {D : Finset X}
    (hD : D.card = c) {j : Fin k} (hj : D ⊆ Y j) : bd D ∈ coveredSpan Y c :=
  Submodule.subset_span (mem_coe.2 (mem_image_of_mem bd (mem_filter.2
    ⟨mem_powersetCard.2 ⟨subset_univ D, hD⟩, j, hj⟩)))

private theorem bd_mem_of_swaps {k : ℕ} {Y : Fin k → Finset X} {c : ℕ} {C : Finset X} {x : X}
    (hx : x ∉ C) (h : ∀ y ∈ C, bd (insert x (C.erase y)) ∈ coveredSpan Y c) :
    bd C ∈ coveredSpan Y c := by
  rw [bd_eq_sum hx]
  exact Submodule.sum_mem _ h

private theorem bd_mem_of_isFixingTaxonChain {k : ℕ} {Y : Fin k → Finset X} {c : ℕ}
    {L : List (Finset X)} (hL : IsFixingTaxonChain Y c L) (i : ℕ) (hi : i < L.length) :
    bd L[i] ∈ coveredSpan Y c := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    obtain ⟨hcard, x, -, hxL, hx⟩ := hL i hi
    refine bd_mem_of_swaps hxL fun y hy => ?_
    have hcardD : (insert x (L[i].erase y)).card = c := by rw [card_insert_erase hxL hy, hcard]
    obtain ⟨j, hj⟩ := hx y hy
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left] at hj
      exact bd_mem_of_subset hcardD hj
    | right m =>
      rw [Fin.append_right] at hj
      rw [eq_of_subset_of_card_le hj (by rw [hcardD, (hL m.1 (m.2.trans hi)).1])]
      exact ih m.1 m.2 _

private theorem bd_mem_of_isFixingTaxonTraceable {k : ℕ} {Y : Fin k → Finset X} {c : ℕ}
    (hY : IsFixingTaxonTraceable Y c) {C : Finset X} (hC : C.card = c) :
    bd C ∈ coveredSpan Y c := by
  by_cases hcov : ∃ j, C ⊆ Y j
  · obtain ⟨j, hj⟩ := hcov
    exact bd_mem_of_subset hC hj
  obtain ⟨-, x, hxC, hres⟩ := hY C ⟨hC, fun j hj => hcov ⟨j, hj⟩⟩
  refine bd_mem_of_swaps hxC fun y hy => ?_
  have hcardD : (insert x (C.erase y)).card = c := by rw [card_insert_erase hxC hy, hC]
  rcases hres y hy with hD | ⟨z, -, hzD, hz⟩ | ⟨-, L, -, hL, hlast⟩
  · obtain ⟨j, hj⟩ : ∃ j, insert x (C.erase y) ⊆ Y j := by
      by_contra hno
      exact hD ⟨hcardD, fun j hj => hno ⟨j, hj⟩⟩
    exact bd_mem_of_subset hcardD hj
  · exact bd_mem_of_swaps hzD fun w hw =>
      let ⟨j, hj⟩ := hz w hw
      bd_mem_of_subset (by rw [card_insert_erase hzD hw, hcardD]) hj
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hlast
    obtain ⟨h, hD⟩ := hlast
    exact hD ▸ bd_mem_of_isFixingTaxonChain hL _ h

omit [Fintype X] in
-- For sets `C` and `D` containing `t`, the boundary of `C` takes the value `1` at `D \ {t}` if
-- `C = D` and `0` otherwise.
private theorem bd_apply_erase {t : X} {C D : Finset X} (htC : t ∈ C) (htD : t ∈ D) :
    bd C (D.erase t) = if C = D then 1 else 0 := by
  rw [bd, Finset.sum_apply, sum_eq_single t]
  · rw [Pi.single_apply]
    refine if_congr ⟨fun h => ?_, fun h => h ▸ rfl⟩ rfl rfl
    rw [← insert_erase htC, ← insert_erase htD, h]
  · intro y _ hyt
    rw [Pi.single_apply, ite_eq_right]
    intro h
    have : t ∈ C.erase y := mem_erase.2 ⟨Ne.symm hyt, htC⟩
    rw [← h] at this
    exact notMem_erase t D this
  · exact fun h => absurd htC h

omit [Fintype X] in
-- The boundaries of distinct sets containing a common taxon `t` are linearly independent.
private theorem linearIndependent_bd {t : X} (A : Finset (Finset X)) (hA : ∀ C ∈ A, t ∈ C) :
    LinearIndependent (ZMod 2) fun C : A => bd C.1 := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have h := congrFun hsum (i.1.erase t)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    bd_apply_erase (hA _ (Subtype.prop _)) (hA _ i.2)] at h
  rw [sum_eq_single i (fun b _ hb => by rw [ite_eq_right fun h => hb (Subtype.ext h), mul_zero])
    (fun h => absurd hi h), ite_eq_left rfl, mul_one] at h
  exact h

/-- **Fixing taxon traceability needs $\binom{n-1}{c-1}$ covered sets.** Let $X$ be a finite set
of $n$ taxa, $Y_1, \dots, Y_k$ subsets of $X$ and $c$ a natural number with $1 \le c \le n$.
A cross $c$-tuple is a set of $c$ taxa contained in no $Y_j$. The collection is fixing taxon
$c$-traceable when every cross $c$-tuple $C$ is fixing taxon resolvable: some taxon $x \notin C$
makes each of the sets $C_y = (C \setminus \{y\}) \cup \{x\}$, $y \in C$, either lie in some
$Y_j$, or have a fixing taxon $z \notin C_y$ (each set $(C_y \setminus \{w\}) \cup \{z\}$,
$w \in C_y$, lies in some $Y_j$), or be the last member of a sequence $C'_1, \dots, C'_l$
($l \ge 2$) of $c$-element sets in which each $C'_i$ lies in none of
$Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$ such that each set
$(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets. For a fixing
taxon $c$-traceable collection, at least $\binom{n-1}{c-1}$ of the $c$-element subsets of $X$ are
contained in some $Y_j$.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 3.16, second statement, and Corollary 3.18, first statement)][fischer2025perfect],
where Theorem 3.16 is stated for collections of $c$-element sets with $n \ge c \ge 1$ and
Corollary 3.18 counts the quadruples covered by any collection on $n \ge 4$ taxa; the statement
for any collection and every $c$ is derived here. -/
theorem choose_le_card_coveredTuples_of_isFixingTaxonTraceable {k : ℕ} {Y : Fin k → Finset X}
    {c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ Fintype.card X) (hY : IsFixingTaxonTraceable Y c) :
    (Fintype.card X - 1).choose (c - 1) ≤ (coveredTuples Y c).card := by
  obtain ⟨t⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  set A := (univ.powersetCard c).filter ({t} ⊆ ·) with hA
  have hli := linearIndependent_bd A fun C hC => singleton_subset_iff.1 (mem_filter.1 hC).2
  have hle : Submodule.span (ZMod 2) (Set.range fun C : A => bd C.1) ≤ coveredSpan Y c := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨C, rfl⟩
    exact bd_mem_of_isFixingTaxonTraceable hY (mem_powersetCard.1 (mem_filter.1 C.2).1).2
  calc (Fintype.card X - 1).choose (c - 1) = A.card := by
        rw [hA, card_filter_powersetCard_subset {t} univ c (singleton_subset_iff.2 (mem_univ t))
          (by rw [card_singleton]; omega), card_singleton, card_univ]
    _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun C : A => bd C.1)) := by
        rw [finrank_span_eq_card hli, Fintype.card_coe]
    _ ≤ Module.finrank (ZMod 2) (coveredSpan Y c) := Submodule.finrank_mono hle
    _ ≤ ((coveredTuples Y c).image bd).card := finrank_span_finset_le_card _
    _ ≤ (coveredTuples Y c).card := card_image_le

/-- **A fixing taxon traceable collection of $c$-element sets has at least $\binom{n-1}{c-1}$
members.** Let $X$ be a finite set of $n$ taxa, $Y_1, \dots, Y_k$ subsets of $X$ and $c$ a natural
number with $1 \le c \le n$. A cross $c$-tuple is a set of $c$ taxa contained in no $Y_j$. The
collection is fixing taxon $c$-traceable when every cross $c$-tuple $C$ is fixing taxon
resolvable: some taxon $x \notin C$ makes each of the sets $C_y = (C \setminus \{y\}) \cup \{x\}$,
$y \in C$, either lie in some $Y_j$, or have a fixing taxon $z \notin C_y$ (each set
$(C_y \setminus \{w\}) \cup \{z\}$, $w \in C_y$, lies in some $Y_j$), or be the last member of a
sequence $C'_1, \dots, C'_l$ ($l \ge 2$) of $c$-element sets in which each $C'_i$ lies in none of
$Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$ such that each set
$(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets. If every $Y_j$ has
exactly $c$ taxa and fixing taxon $c$-traceability holds, then $k \ge \binom{n-1}{c-1}$.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 3.16, second statement)][fischer2025perfect], stated there for $n \ge c \ge 1$. -/
theorem choose_le_of_isFixingTaxonTraceable {k : ℕ} {Y : Fin k → Finset X} {c : ℕ}
    (hc : 1 ≤ c) (hcn : c ≤ Fintype.card X) (hYc : ∀ j, (Y j).card = c)
    (hY : IsFixingTaxonTraceable Y c) : (Fintype.card X - 1).choose (c - 1) ≤ k := by
  refine (choose_le_card_coveredTuples_of_isFixingTaxonTraceable hc hcn hY).trans ?_
  calc (coveredTuples Y c).card ≤ (univ.image Y).card := card_le_card fun D hD => by
        obtain ⟨hDc, j, hj⟩ := mem_filter.1 hD
        rw [eq_of_subset_of_card_le hj (by rw [hYc j, (mem_powersetCard.1 hDc).2])]
        exact mem_image_of_mem Y (mem_univ j)
    _ ≤ (univ : Finset (Fin k)).card := card_image_le
    _ = k := by rw [card_univ, Fintype.card_fin]

end

end Domains.Biology.Phylogenetics.FixingTaxonTraceability
