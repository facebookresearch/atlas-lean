/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
public import Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scoring a tripartition against a polytomy by shared quartets

ASTRAL builds a species tree from gene trees by a dynamic program over tripartitions of the taxa.
An internal node of a binary species tree splits the taxa into a tripartition
$T = (A \mid B \mid C)$, and a gene-tree node with $d$ subtrees splits them into the leaf sets
$M_1, \dots, M_d$ of those subtrees. With $a_i = |A \cap M_i|$, $b_i = |B \cap M_i|$ and
$c_i = |C \cap M_i|$, the quartet-intersection score $\mathrm{QI}(T, M)$ adds up
$\frac{a_i + b_j + c_k - 3}{2} a_i b_j c_k$ over the ordered triples $(i, j, k)$ of pairwise
distinct indices. For disjoint parts, each summand is a natural number, the score counts the
four-taxon sets whose topology both nodes induce in the same way, and it has a closed form in
which every sum runs over the $d$ indices only. For a unit-cost real RAM, the module also fixes a
memory layout of $d$ and the numbers $a_i$, $b_i$, $c_i$, and the output cell of the score. For
gene trees given rooted by their clusters, it defines the parts at their nodes, the weight $w(T)$
of a tripartition against them, and a memory layout of the tripartition and the trees.

## Main definitions

* `quartetIntersectionScore`: the score $\mathrm{QI}(T, M)$, a rational number, for arbitrary
  finite sets $A$, $B$, $C$ and $M_1, \dots, M_d$.
* `InducesQuartet`: a node whose subtrees have the leaf sets $P_i$ induces the quartet topology
  $xy \mid zu$ through the pair $x, y$.
* `sharedQuartets`: the four-taxon sets whose topology the tripartition and the node induce in
  the same way.
* `tripartitionWeight`: the weight $w(T) = \sum_g \sum_{v \in N(g)} \frac12 \mathrm{QI}(T, M_v)$
  of a tripartition against given internal nodes of a collection of gene trees.
* `ramInput`: the memory of a unit-cost real RAM holding $d$ in cell $0$ and $a_i$, $b_i$, $c_i$ in
  cells $3i - 2$, $3i - 1$, $3i$, with $0$ elsewhere.
* `OutputsScore`: a memory holds $\mathrm{QI}(T, M)$ in cell $0$.
* `nodeParts`: the parts at a node of a gene tree given rooted by its clusters.
* `forestWeight`: the weight $w(T)$ of a tripartition against gene trees given rooted by their
  clusters.
* `EncodesForest`: a memory of a unit-cost real RAM that holds a tripartition and gene trees.

## Main results

* `quartetIntersectionScore_eq_card_and_closed_form`: for pairwise disjoint $A$, $B$, $C$ and
  pairwise disjoint $M_1, \dots, M_d$ (parts may be empty), each summand of $\mathrm{QI}(T, M)$
  equals the natural number
  $\binom{a_i}{2} b_j c_k + a_i \binom{b_j}{2} c_k + a_i b_j \binom{c_k}{2}$, the score equals
  the number of four-taxon sets whose topology both nodes induce in the same way, and it equals the
  closed form Eq. (6) of the source, given in the proof of its Lemma 1.

## Implementation notes

All the taxa together form a finite set, and the four-taxon sets are
`Cslib.Bioinformatics.Phylogenetics.Splits.quartets`. The tripartition enters `InducesQuartet` as
the family of its three parts.

A gene tree is given rooted, by its clusters: a hierarchy $H$ on its set $L$ of taxa
(`Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy`), whose internal nodes and children are
`MultifurcatingHistories.internalNodes` and `MultifurcatingHistories.children`. The parts at a
node (`nodeParts`) are those of the corresponding node of the unrooted gene tree, and
`forestWeight` lists them in the order given by `Finset.equivFin`; the score does not depend on
that order (the private lemma `quartetIntersectionScore_equiv`).

The computation of the score in $\Theta(d)$ time (Lemma 1 of the source) is stated by
`quartetIntersectionScore_linear_unit_cost` for one program of the unit-cost real RAM
`Cslib.Computability.RealExpRAM`: from `ramInput`, it halts within $K (d + 1)$ steps on a memory
satisfying `OutputsScore`, and it does not halt within $t$ steps when $c t < d$. The bound on the
total degree of the internal nodes of $k$ gene trees with at most $n$ taxa each, and the
computation of the weight in $O(nk)$ time (the sentence before Corollary 2 of the source, and
Corollary 2) are stated by `forestWeight_degree_sum_and_unit_cost`, from `EncodesForest`. Not
stated: the cost $\Theta(d^3)$ of evaluating the triple sum term by term, which the source
attributes to ASTRAL-II without giving its program.

## References

* [C. Zhang, M. Rabiee, E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial time species tree
  reconstruction from partially resolved gene trees* (Methods: "Notations and definitions",
  Eqs. (3)–(4), and "Efficient handling of Polytomies", Lemma 1 and its proof, Eqs. (5)–(6),
  and Corollary 2 and the sentence before it)][zhang2018astral]
* The ATLAS roadmap page *Linear-time scoring of a tripartition against a polytomy*, for the
  description of the quartets that the score counts and for the factorization of its summand.
-/

public section

open Finset Function
open Cslib.Bioinformatics.Phylogenetics.Splits (quartets)
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (children internalNodes)

namespace Domains.Biology.Phylogenetics.TripartitionQuartetScore

variable {α : Type}

/-- **Quartet topology induced by a node through a pair.** A node of an unrooted tree whose
subtrees have the leaf sets $P_i$ ($i \in I$) induces the quartet topology $xy \mid zu$ through the
pair $x, y$, for taxa $x$, $y$, $z$, $u$ (not necessarily distinct), when some part $P_i$ contains
both $x$ and $y$, and two further parts $P_j$ and $P_k$ contain $z$ and $u$ respectively, with
$i$, $j$ and $k$ pairwise distinct. The sets $P_i$ are arbitrary finite sets of taxa.

Source: the ATLAS roadmap page *Linear-time scoring of a tripartition against a polytomy*, which
describes in this way the quartet topologies that a node induces, for the quartet topologies that a
single node fixes in [C. Zhang, M. Rabiee, E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial time
species tree reconstruction from partially resolved gene trees* (Methods, text after Eq. (4), and
Lemma 1)][zhang2018astral], where the subtrees around every node of an unrooted tree give a
partition of the taxa (Methods, "Notations and definitions"); the arbitrary index set and parts
are introduced here. -/
def InducesQuartet {ι : Type*} (P : ι → Finset α) (x y z u : α) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ P i ∧ y ∈ P i ∧ z ∈ P j ∧ u ∈ P k

-- `InducesQuartet` unfolded.
theorem inducesQuartet_iff {ι : Type*} {P : ι → Finset α} {x y z u : α} :
    InducesQuartet P x y z u ↔
      ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ P i ∧ y ∈ P i ∧ z ∈ P j ∧ u ∈ P k :=
  Iff.rfl

variable [DecidableEq α] {d : ℕ}

/-- **Quartet-intersection score of a tripartition and a node.** The score $\mathrm{QI}(T, M)$ of a
tripartition $T = (A \mid B \mid C)$ and a node $M$ of degree $d$ of a gene tree with parts
$M_1, \dots, M_d$, for arbitrary finite sets $A$, $B$, $C$, $M_1, \dots, M_d$ of taxa. With
$a_i = |A \cap M_i|$, $b_i = |B \cap M_i|$ and $c_i = |C \cap M_i|$ for $i$ in the set $[d]$ of the
$d$ indices, it is the rational number

$$\mathrm{QI}(T, M) = \sum_{i \in [d]} \sum_{j \in [d] \setminus \{i\}}
\sum_{k \in [d] \setminus \{i, j\}} \frac{a_i + b_j + c_k - 3}{2}\, a_i b_j c_k,$$

a sum over the ordered triples $(i, j, k)$ of pairwise distinct indices, with the factor
$\frac12$ inside each summand.

Source: introduced here, for the score of [C. Zhang, M. Rabiee, E. Sayyari and S. Mirarab,
*ASTRAL-III: polynomial time species tree reconstruction from partially resolved gene trees*
(Methods, Eq. (4))][zhang2018astral], which is defined there for a tripartition $T$ and the
partition $M$ of an internal node of a gene tree, families of pairwise disjoint sets of taxa
(Methods, "Notations and definitions"). -/
def quartetIntersectionScore (A B C : Finset α) (M : Fin d → Finset α) : ℚ :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
    ((#(A ∩ M i) + #(B ∩ M j) + #(C ∩ M k) - 3 : ℚ) / 2) * #(A ∩ M i) * #(B ∩ M j) *
      #(C ∩ M k)

open Classical in
/-- **Quartets induced in the same way by a tripartition and a node.** For a tripartition
$T = (A \mid B \mid C)$ and a node $M$ with parts $M_1, \dots, M_d$, given as arbitrary finite sets
of taxa inside a finite set $L$ of taxa, the four-element sets $\{x, y, z, u\} \subseteq L$ such
that $x$ and $y$ lie in one part of $T$ and in one part of $M$, while $z$ and $u$ lie in the two
other parts of $T$, one in each, and in two further distinct parts of $M$; that is, both nodes
induce the quartet topology $xy \mid zu$ through the pair $x, y$.

Source: the ATLAS roadmap page *Linear-time scoring of a tripartition against a polytomy*, which
defines the quartets induced in the same way by both nodes, for the quartet topologies shared by a
tree whose one internal node is $T$ and a tree whose one internal node is $M$ in [C. Zhang,
M. Rabiee, E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial time species tree reconstruction
from partially resolved gene trees* (Methods, "Efficient handling of Polytomies",
Lemma 1)][zhang2018astral]; the arbitrary finite sets are introduced here. -/
noncomputable def sharedQuartets [Fintype α] (A B C : Finset α) (M : Fin d → Finset α) :
    Finset (Finset α) :=
  quartets.filter fun q => ∃ x y z u, q = {x, y, z, u} ∧ InducesQuartet ![A, B, C] x y z u ∧
    InducesQuartet M x y z u

/-- **Weight of a tripartition against gene-tree nodes.** The weight $w(T)$ of a tripartition
$T = (A \mid B \mid C)$ against a collection of gene trees: for a finite set $G$ of labels (one for
each gene tree), a finite set $N(g)$ of labels for each $g \in G$ (one for each internal node of
that tree) and, for each node label $v$, a number $d_v$ (its degree) and sets
$M_{v,1}, \dots, M_{v,d_v}$ (the leaf sets of its subtrees),

$$w(T) = \sum_{g \in G} \sum_{v \in N(g)} \frac12\, \mathrm{QI}(T, M_v),$$

where $\mathrm{QI}(T, M_v)$ is the sum, over the ordered triples $(i, j, k)$ of pairwise distinct
indices among the $d_v$ indices of $v$, of $\frac{a_i + b_j + c_k - 3}{2} a_i b_j c_k$, with
$a_i = |A \cap M_{v,i}|$, $b_i = |B \cap M_{v,i}|$ and $c_i = |C \cap M_{v,i}|$. The labels are
arbitrary, and $A$, $B$, $C$ and the $M_{v,i}$ are arbitrary finite sets of taxa: nothing requires
them to come from trees.

Source: introduced here, for the weight of [C. Zhang, M. Rabiee, E. Sayyari and S. Mirarab,
*ASTRAL-III: polynomial time species tree reconstruction from partially resolved gene trees*
(Methods, Eq. (3))][zhang2018astral], which sums there over the partitions of all internal nodes
of the input gene trees (Methods, "Notations and definitions", Eq. (1)). -/
def tripartitionWeight {γ κ : Type*} (G : Finset γ) (N : γ → Finset κ) (deg : κ → ℕ)
    (part : (v : κ) → Fin (deg v) → Finset α) (A B C : Finset α) : ℚ :=
  ∑ g ∈ G, ∑ v ∈ N g, 1 / 2 * quartetIntersectionScore A B C (part v)

/-- **Memory input of the counts of a tripartition at a node.** For finite sets $A$, $B$, $C$ and
$M_1, \dots, M_d$ of taxa, with $a_i = |A \cap M_i|$, $b_i = |B \cap M_i|$ and
$c_i = |C \cap M_i|$, the initial memory of a unit-cost real RAM, a function from the natural
numbers (the cell addresses) to the real numbers (the cell contents), in which cell $0$ holds $d$,
cells $3i - 2$, $3i - 1$ and $3i$ hold $a_i$, $b_i$ and $c_i$ for $i = 1, \dots, d$, and every other
cell holds $0$.

Source: introduced here, for the input of the computation of the score from the numbers $a_i$,
$b_i$, $c_i$ in [C. Zhang, M. Rabiee, E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial time
species tree reconstruction from partially resolved gene trees* (Methods, "Efficient handling of
Polytomies", Lemma 1 and its proof)][zhang2018astral], which fixes no machine model. -/
noncomputable def ramInput (A B C : Finset α) (M : Fin d → Finset α) : ℕ → ℝ
  | 0 => d
  | k + 1 =>
    if h : k / 3 < d then
      match k % 3 with
      | 0 => #(A ∩ M ⟨k / 3, h⟩)
      | 1 => #(B ∩ M ⟨k / 3, h⟩)
      | _ => #(C ∩ M ⟨k / 3, h⟩)
    else 0

/-- **Quartet-intersection score in the output cell.** For finite sets $A$, $B$, $C$ and
$M_1, \dots, M_d$ of taxa, a memory of a unit-cost real RAM, a function from the natural numbers
(the cell addresses) to the real numbers (the cell contents), holds in cell $0$ the
quartet-intersection score $\mathrm{QI}(T, M)$ of $T = (A \mid B \mid C)$ and the node $M$ with
parts $M_1, \dots, M_d$: with $a_i = |A \cap M_i|$, $b_i = |B \cap M_i|$ and
$c_i = |C \cap M_i|$, the sum of $\frac{a_i + b_j + c_k - 3}{2} a_i b_j c_k$ over the ordered
triples $(i, j, k)$ of pairwise distinct indices among $1, \dots, d$.

Source: introduced here, for the output of the computation of the score in [C. Zhang, M. Rabiee,
E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial time species tree reconstruction from partially
resolved gene trees* (Methods, "Efficient handling of Polytomies", Lemma 1)][zhang2018astral],
which fixes no machine model. -/
def OutputsScore (A B C : Finset α) (M : Fin d → Finset α) (mem : ℕ → ℝ) : Prop :=
  mem 0 = quartetIntersectionScore A B C M

/-- **Parts at a node of a rooted gene tree.** For a gene tree on a finite set $L$ of taxa, given
rooted by its clusters $H$ (a hierarchy on $L$: the leaf sets below its nodes), and its node with
cluster $X$, the parts of the corresponding node of the unrooted gene tree: the clusters of the
children of $X$ (the maximal members of $H$ strictly inside $X$) and, unless $X$ is the root
cluster $L$, the set $L \setminus X$ of the other taxa of the tree. When $H$ is a hierarchy on
$L$ and $X \in H$, their number is the degree of the node: its number of children, plus one
unless $X = L$.

Source: introduced here, for the partition of an internal node of a gene tree in [C. Zhang,
M. Rabiee, E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial time species tree reconstruction
from partially resolved gene trees* (Methods, "Notations and definitions")][zhang2018astral],
where each internal node of an unrooted gene tree splits the leaves of the tree into the leaf sets
of the subtrees around it. -/
noncomputable def nodeParts (L : Finset α) (H : Finset (Finset α)) (X : Finset α) :
    Finset (Finset α) :=
  if X = L then children H X else insert (L \ X) (children H X)

/-- **Weight of a tripartition against rooted gene trees.** For a tripartition
$T = (A \mid B \mid C)$ and gene trees $g = 0, \dots, k - 1$, the $g$-th on a finite set $L_g$ of
taxa and given rooted by its clusters $H_g$, the weight

$$w(T) = \sum_{g} \sum_{X} \frac12\, \mathrm{QI}(T, M_{g,X}),$$

where $X$ runs over the internal nodes of tree $g$ (its clusters with at least two taxa) and
$M_{g,X}$ lists the parts at $X$ (the clusters of its children and, unless $X = L_g$, the set
$L_g \setminus X$) in a fixed order, on which the score does not depend. Here
$\mathrm{QI}(T, M)$, for parts $M_1, \dots, M_d$, is the sum of
$\frac{a_i + b_j + c_l - 3}{2} a_i b_j c_l$ over the ordered triples $(i, j, l)$ of pairwise
distinct indices, with $a_i = |A \cap M_i|$, $b_i = |B \cap M_i|$ and $c_i = |C \cap M_i|$. The
sets $A$, $B$, $C$, $L_g$ and the members of $H_g$ are arbitrary finite sets of taxa.

Source: introduced here, for the weight of [C. Zhang, M. Rabiee, E. Sayyari and S. Mirarab,
*ASTRAL-III: polynomial time species tree reconstruction from partially resolved gene trees*
(Methods, Eq. (3))][zhang2018astral], which sums there over the partitions of all internal nodes
of the input gene trees (Methods, "Notations and definitions", Eq. (1)). -/
noncomputable def forestWeight {k : ℕ} (A B C : Finset α) (L : Fin k → Finset α)
    (H : Fin k → Finset (Finset α)) : ℚ :=
  tripartitionWeight univ (fun g => (internalNodes (H g)).image fun X => (g, X))
    (fun v => #(nodeParts (L v.1) (H v.1) v.2))
    (fun v i => ((nodeParts (L v.1) (H v.1) v.2).equivFin.symm i : Finset α)) A B C

/-- **Memory input of a tripartition and rooted gene trees.** For $n$ taxa numbered
$0, \dots, n - 1$, sets $A$, $B$, $C$ of them, and gene trees $g = 0, \dots, k - 1$, the $g$-th on
a set $L_g$ of taxa and given rooted by its clusters $H_g$, with $m_g = |H_g|$ nodes, a memory of a
unit-cost real RAM, a function from the natural numbers (the cell addresses) to the real numbers
(the cell contents), encodes them when:

* cells $64$ and $65$ hold $n$ and $k$;
* cell $66 + x$ holds $1$ when the taxon $x$ lies in $A$, otherwise $2$ when it lies in $B$,
  otherwise $3$ when it lies in $C$, and otherwise $0$;
* the trees follow one another from cell $66 + n$: tree $g$ fills the $1 + 2 m_g$ cells from cell
  $s_g = 66 + n + \sum_{h < g} (1 + 2 m_h)$, and, for some numbering $0, \dots, m_g - 1$ of its
  nodes, cell $s_g$ holds $m_g$, cell $s_g + 1 + 2j$ holds $0$ when node $j$ is the root and
  $p + 1$ when node $j$ is a child of node $p$, and cell $s_g + 2 + 2j$ holds $x + 1$ when node
  $j$ is the leaf of the taxon $x$ (cluster $\{x\}$) and $0$ when it is an internal node.

Cells below $64$ are free as work registers, and no other cell is constrained.

Source: introduced here, for the input of the computation of the weight in [C. Zhang, M. Rabiee,
E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial time species tree reconstruction from partially
resolved gene trees* (Methods, "Efficient handling of Polytomies", Corollary 2)][zhang2018astral],
which fixes no machine model and no encoding of the gene trees. -/
def EncodesForest {n k : ℕ} (mem : ℕ → ℝ) (A B C : Finset (Fin n)) (L : Fin k → Finset (Fin n))
    (H : Fin k → Finset (Finset (Fin n))) : Prop :=
  mem 64 = n ∧ mem 65 = k ∧
    (∀ x : Fin n, mem (66 + x) = if x ∈ A then 1 else if x ∈ B then 2 else if x ∈ C then 3 else 0) ∧
    ∀ g : Fin k, ∃ e : Fin #(H g) ≃ H g,
      mem (66 + n + ∑ h ∈ univ.filter (· < g), (1 + 2 * #(H h))) = #(H g) ∧
      ∀ j : Fin #(H g),
        ((e j : Finset (Fin n)) = L g →
          mem (66 + n + ∑ h ∈ univ.filter (· < g), (1 + 2 * #(H h)) + 1 + 2 * j) = 0) ∧
        (∀ p : Fin #(H g), (e j : Finset (Fin n)) ∈ children (H g) (e p) →
          mem (66 + n + ∑ h ∈ univ.filter (· < g), (1 + 2 * #(H h)) + 1 + 2 * j) =
            ((p : ℕ) + 1 : ℕ)) ∧
        (∀ x : Fin n, (e j : Finset (Fin n)) = {x} →
          mem (66 + n + ∑ h ∈ univ.filter (· < g), (1 + 2 * #(H h)) + 2 + 2 * j) =
            ((x : ℕ) + 1 : ℕ)) ∧
        (2 ≤ #(e j : Finset (Fin n)) →
          mem (66 + n + ∑ h ∈ univ.filter (· < g), (1 + 2 * #(H h)) + 2 + 2 * j) = 0)

/-! ### Unfolding lemmas -/

-- `quartetIntersectionScore` unfolded.
theorem quartetIntersectionScore_def (A B C : Finset α) (M : Fin d → Finset α) :
    quartetIntersectionScore A B C M =
      ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
        ((#(A ∩ M i) + #(B ∩ M j) + #(C ∩ M k) - 3 : ℚ) / 2) * #(A ∩ M i) * #(B ∩ M j) *
          #(C ∩ M k) := by
  rw [quartetIntersectionScore]

-- Membership in `sharedQuartets` unfolded.
theorem mem_sharedQuartets [Fintype α] {A B C : Finset α} {M : Fin d → Finset α}
    {q : Finset α} :
    q ∈ sharedQuartets A B C M ↔ q ∈ quartets ∧ ∃ x y z u, q = {x, y, z, u} ∧
      InducesQuartet ![A, B, C] x y z u ∧ InducesQuartet M x y z u := by
  classical
  rw [sharedQuartets, mem_filter]

-- `tripartitionWeight` unfolded.
theorem tripartitionWeight_def {γ κ : Type*} (G : Finset γ) (N : γ → Finset κ) (deg : κ → ℕ)
    (part : (v : κ) → Fin (deg v) → Finset α) (A B C : Finset α) :
    tripartitionWeight G N deg part A B C =
      ∑ g ∈ G, ∑ v ∈ N g, 1 / 2 * quartetIntersectionScore A B C (part v) := by
  rw [tripartitionWeight]

-- Cell `0` of `ramInput` holds `d`.
theorem ramInput_zero (A B C : Finset α) (M : Fin d → Finset α) : ramInput A B C M 0 = d := by
  rw [ramInput]

-- Cells `3i + 1`, `3i + 2` and `3i + 3` of `ramInput` hold the counts of part `i`.
theorem ramInput_three_mul_add_one (A B C : Finset α) (M : Fin d → Finset α) (i : Fin d) :
    ramInput A B C M (3 * i + 1) = #(A ∩ M i) := by
  have h : 3 * (i : ℕ) / 3 < d := by omega
  have hi : (⟨3 * (i : ℕ) / 3, h⟩ : Fin d) = i := Fin.ext (by simp)
  have hm : 3 * (i : ℕ) % 3 = 0 := by omega
  rw [ramInput]
  simp only [h, ↓reduceDIte, hm, hi]

theorem ramInput_three_mul_add_two (A B C : Finset α) (M : Fin d → Finset α) (i : Fin d) :
    ramInput A B C M (3 * i + 2) = #(B ∩ M i) := by
  have h : (3 * (i : ℕ) + 1) / 3 < d := by omega
  have hi : (⟨(3 * (i : ℕ) + 1) / 3, h⟩ : Fin d) = i := Fin.ext (by simp only; omega)
  have hm : (3 * (i : ℕ) + 1) % 3 = 1 := by omega
  rw [show 3 * (i : ℕ) + 2 = (3 * i + 1) + 1 by omega, ramInput]
  simp only [h, ↓reduceDIte, hm, hi]

theorem ramInput_three_mul_add_three (A B C : Finset α) (M : Fin d → Finset α) (i : Fin d) :
    ramInput A B C M (3 * i + 3) = #(C ∩ M i) := by
  have h : (3 * (i : ℕ) + 2) / 3 < d := by omega
  have hi : (⟨(3 * (i : ℕ) + 2) / 3, h⟩ : Fin d) = i := Fin.ext (by simp only; omega)
  have hm : (3 * (i : ℕ) + 2) % 3 = 2 := by omega
  rw [show 3 * (i : ℕ) + 3 = (3 * i + 2) + 1 by omega, ramInput]
  simp only [h, ↓reduceDIte, hm, hi]

-- The cells of `ramInput` after cell `3d` hold `0`.
theorem ramInput_of_lt (A B C : Finset α) (M : Fin d → Finset α) {m : ℕ} (hm : 3 * d < m) :
    ramInput A B C M m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h : ¬ k / 3 < d := by omega
  rw [ramInput]
  simp only [h, ↓reduceDIte]

-- `OutputsScore` unfolded.
theorem outputsScore_iff {A B C : Finset α} {M : Fin d → Finset α} {mem : ℕ → ℝ} :
    OutputsScore A B C M mem ↔ mem 0 = quartetIntersectionScore A B C M :=
  Iff.rfl

-- `nodeParts` unfolded.
theorem nodeParts_def (L : Finset α) (H : Finset (Finset α)) (X : Finset α) :
    nodeParts L H X = if X = L then children H X else insert (L \ X) (children H X) := by
  rw [nodeParts]

-- `forestWeight` unfolded.
theorem forestWeight_def {k : ℕ} (A B C : Finset α) (L : Fin k → Finset α)
    (H : Fin k → Finset (Finset α)) :
    forestWeight A B C L H =
      tripartitionWeight univ (fun g => (internalNodes (H g)).image fun X => (g, X))
        (fun v => #(nodeParts (L v.1) (H v.1) v.2))
        (fun v i => ((nodeParts (L v.1) (H v.1) v.2).equivFin.symm i : Finset α)) A B C := by
  rw [forestWeight]

-- `EncodesForest` unfolded.
theorem encodesForest_iff {n k : ℕ} {mem : ℕ → ℝ} {A B C : Finset (Fin n)}
    {L : Fin k → Finset (Fin n)} {H : Fin k → Finset (Finset (Fin n))} :
    EncodesForest mem A B C L H ↔
      mem 64 = n ∧ mem 65 = k ∧
        (∀ x : Fin n,
          mem (66 + x) = if x ∈ A then 1 else if x ∈ B then 2 else if x ∈ C then 3 else 0) ∧
        ∀ g : Fin k, ∃ e : Fin #(H g) ≃ H g,
          mem (66 + n + ∑ h ∈ univ.filter (· < g), (1 + 2 * #(H h))) = #(H g) ∧
          ∀ j : Fin #(H g),
            ((e j : Finset (Fin n)) = L g →
              mem (66 + n + ∑ h ∈ univ.filter (· < g), (1 + 2 * #(H h)) + 1 + 2 * j) = 0) ∧
            (∀ p : Fin #(H g), (e j : Finset (Fin n)) ∈ children (H g) (e p) →
              mem (66 + n + ∑ h ∈ univ.filter (· < g), (1 + 2 * #(H h)) + 1 + 2 * j) =
                ((p : ℕ) + 1 : ℕ)) ∧
            (∀ x : Fin n, (e j : Finset (Fin n)) = {x} →
              mem (66 + n + ∑ h ∈ univ.filter (· < g), (1 + 2 * #(H h)) + 2 + 2 * j) =
                ((x : ℕ) + 1 : ℕ)) ∧
            (2 ≤ #(e j : Finset (Fin n)) →
              mem (66 + n + ∑ h ∈ univ.filter (· < g), (1 + 2 * #(H h)) + 2 + 2 * j) = 0) :=
  Iff.rfl

/-! ### Sums over ordered triples of distinct indices -/

/-- Each summand of the score is a natural number. -/
private theorem summand_eq (a b c : ℕ) : ((a + b + c - 3 : ℚ) / 2) * a * b * c =
    ((a.choose 2 * b * c + a * b.choose 2 * c + a * b * c.choose 2 : ℕ) : ℚ) := by
  push_cast [Nat.cast_choose_two]
  ring

/-- The ordered triples of pairwise distinct indices. -/
private def triples (d : ℕ) : Finset (Fin d × Fin d × Fin d) :=
  univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private theorem mem_triples {t : Fin d × Fin d × Fin d} :
    t ∈ triples d ↔ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  simp [triples]

private theorem sum_erase_erase {β : Type*} [AddCommMonoid β] (g : Fin d → Fin d → Fin d → β) :
    ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, g i j k =
      ∑ t ∈ triples d, g t.1 t.2.1 t.2.2 := by
  rw [triples, sum_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [← univ_product_univ, sum_product]
  simp only [← filter_ne', filter_filter, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    simp
  · rw [ite_eq_left hji]
    refine sum_congr rfl fun k _ => if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Ne.symm hji, Ne.symm h1, Ne.symm h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨Ne.symm h1, Ne.symm h2⟩

/-- The score does not change when the parts are permuted. -/
private theorem quartetIntersectionScore_comp_perm (σ : Equiv.Perm (Fin d)) (A B C : Finset α)
    (M : Fin d → Finset α) :
    quartetIntersectionScore A B C (M ∘ σ) = quartetIntersectionScore A B C M := by
  let g : Fin d → Fin d → Fin d → ℚ := fun i j k =>
    ((#(A ∩ M i) + #(B ∩ M j) + #(C ∩ M k) - 3 : ℚ) / 2) * #(A ∩ M i) * #(B ∩ M j) * #(C ∩ M k)
  have h1 : quartetIntersectionScore A B C (M ∘ σ) =
      ∑ t ∈ triples d, g (σ t.1) (σ t.2.1) (σ t.2.2) :=
    sum_erase_erase fun i j k => g (σ i) (σ j) (σ k)
  have h2 : quartetIntersectionScore A B C M = ∑ t ∈ triples d, g t.1 t.2.1 t.2.2 :=
    sum_erase_erase g
  rw [h1, h2]
  refine sum_nbij' (fun t => (σ t.1, σ t.2.1, σ t.2.2))
    (fun t => (σ.symm t.1, σ.symm t.2.1, σ.symm t.2.2)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    simp only [mem_triples] at ht ⊢
    exact ⟨σ.injective.ne ht.1, σ.injective.ne ht.2.1, σ.injective.ne ht.2.2⟩
  · intro t ht
    simp only [mem_triples] at ht ⊢
    exact ⟨σ.symm.injective.ne ht.1, σ.symm.injective.ne ht.2.1, σ.symm.injective.ne ht.2.2⟩
  · intro t _
    simp
  · intro t _
    simp

/-- The scores of two listings of the same parts, each listing every part once, agree. -/
private theorem quartetIntersectionScore_equiv {P : Finset (Finset α)} (e₁ e₂ : Fin d ≃ P)
    (A B C : Finset α) :
    quartetIntersectionScore A B C (fun i => (e₁ i : Finset α)) =
      quartetIntersectionScore A B C (fun i => (e₂ i : Finset α)) := by
  have h : (fun i => (e₁ i : Finset α)) = (fun i => (e₂ i : Finset α)) ∘ (e₁.trans e₂.symm) := by
    funext i
    simp
  rw [h, quartetIntersectionScore_comp_perm]

private theorem sum_triples_swap {β : Type*} [AddCommMonoid β] (g : Fin d → Fin d → Fin d → β) :
    ∑ t ∈ triples d, g t.1 t.2.1 t.2.2 = ∑ t ∈ triples d, g t.2.1 t.1 t.2.2 := by
  refine sum_nbij' (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    intro t ht
    simp only [mem_triples] at ht ⊢
    exact ⟨ht.1.symm, ht.2.2, ht.2.1⟩

private theorem sum_triples_cycle {β : Type*} [AddCommMonoid β] (g : Fin d → Fin d → Fin d → β) :
    ∑ t ∈ triples d, g t.1 t.2.1 t.2.2 = ∑ t ∈ triples d, g t.2.1 t.2.2 t.1 := by
  refine sum_nbij' (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro t ht
    simp only [mem_triples] at ht ⊢
    exact ⟨ht.2.1.symm, ht.2.2.symm, ht.1⟩
  · intro t ht
    simp only [mem_triples] at ht ⊢
    exact ⟨ht.2.2, ht.1.symm, ht.2.1.symm⟩

/-- The sum of `C(x_i, 2) y_j z_k` over the ordered triples of distinct indices, by single sums. -/
private theorem sum_triples_choose_eq (x y z : Fin d → ℕ) :
    ∑ t ∈ triples d, ((x t.1).choose 2 * y t.2.1 * z t.2.2 : ℚ) =
      ∑ i, ((x i).choose 2 : ℚ) *
        ((∑ j, (y j : ℚ) - y i) * (∑ j, (z j : ℚ) - z i) - ∑ j, (y j : ℚ) * z j + y i * z i) := by
  rw [← sum_erase_erase fun i j k => ((x i).choose 2 * y j * z k : ℚ)]
  refine sum_congr rfl fun i _ => ?_
  have hz : ∀ j ∈ univ.erase i,
      ∑ k ∈ (univ.erase i).erase j, (z k : ℚ) = ∑ k, (z k : ℚ) - z i - z j := fun j hj => by
    rw [sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i)]
  calc ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, ((x i).choose 2 * y j * z k : ℚ)
      = ∑ j ∈ univ.erase i, ((x i).choose 2 : ℚ) *
          (y j * (∑ k, (z k : ℚ) - z i) - y j * z j) := by
        refine sum_congr rfl fun j hj => ?_
        rw [← mul_sum, hz j hj]
        ring
    _ = _ := by
        rw [← mul_sum, sum_sub_distrib, ← sum_mul, sum_erase_eq_sub (mem_univ i),
          sum_erase_eq_sub (mem_univ i)]
        ring

/-- The score as a sum of three sums, each with the pair taken from one part of the tripartition. -/
private theorem quartetIntersectionScore_eq_sum_triples (A B C : Finset α)
    (M : Fin d → Finset α) :
    quartetIntersectionScore A B C M =
      ∑ t ∈ triples d, ((#(A ∩ M t.1)).choose 2 * #(B ∩ M t.2.1) * #(C ∩ M t.2.2) : ℚ) +
      ∑ t ∈ triples d, ((#(B ∩ M t.1)).choose 2 * #(A ∩ M t.2.1) * #(C ∩ M t.2.2) : ℚ) +
      ∑ t ∈ triples d, ((#(C ∩ M t.1)).choose 2 * #(A ∩ M t.2.1) * #(B ∩ M t.2.2) : ℚ) := by
  rw [quartetIntersectionScore]
  simp only [summand_eq]
  rw [sum_erase_erase fun i j k => (((#(A ∩ M i)).choose 2 * #(B ∩ M j) * #(C ∩ M k) +
    #(A ∩ M i) * (#(B ∩ M j)).choose 2 * #(C ∩ M k) +
    #(A ∩ M i) * #(B ∩ M j) * (#(C ∩ M k)).choose 2 : ℕ) : ℚ)]
  push_cast
  rw [sum_add_distrib, sum_add_distrib,
    sum_triples_swap fun i j k => (#(A ∩ M i) * ((#(B ∩ M j)).choose 2 : ℚ) * #(C ∩ M k)),
    sum_triples_cycle fun i j k => (#(A ∩ M i) * #(B ∩ M j) * ((#(C ∩ M k)).choose 2 : ℚ))]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_ <;>
    exact sum_congr rfl fun t _ => by ring

/-! ### Counting the shared quartets -/

/-- The unions `S ∪ {z, u}` of a two-element subset `S` of `X ∩ M_i` with `{z, u}`, for
`z ∈ Y ∩ M_j` and `u ∈ Z ∩ M_k`, for the triple `t = (i, j, k)`; they have four elements when `X`,
`Y` and `Z` are pairwise disjoint. -/
private def pairSets (X Y Z : Finset α) (M : Fin d → Finset α) (t : Fin d × Fin d × Fin d) :
    Finset (Finset α) :=
  ((X ∩ M t.1).powersetCard 2 ×ˢ ((Y ∩ M t.2.1) ×ˢ (Z ∩ M t.2.2))).image
    fun p => insert p.2.1 (insert p.2.2 p.1)

private theorem mem_pairSets {X Y Z : Finset α} {M : Fin d → Finset α}
    {t : Fin d × Fin d × Fin d} {q : Finset α} :
    q ∈ pairSets X Y Z M t ↔ ∃ S, (S ⊆ X ∩ M t.1 ∧ #S = 2) ∧ ∃ z ∈ Y ∩ M t.2.1,
      ∃ u ∈ Z ∩ M t.2.2, insert z (insert u S) = q := by
  simp only [pairSets, mem_image, mem_product, mem_powersetCard, Prod.exists]
  constructor
  · rintro ⟨S, z, u, ⟨hS, hz, hu⟩, rfl⟩
    exact ⟨S, hS, z, hz, u, hu, rfl⟩
  · rintro ⟨S, hS, z, hz, u, hu, rfl⟩
    exact ⟨S, z, u, ⟨hS, hz, hu⟩, rfl⟩

/-- The traces of `S ∪ {z, u}` on three pairwise disjoint sets holding `S`, `z` and `u`. -/
private theorem inter_insert_insert {X Y Z S : Finset α} {z u : α} (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hS : S ⊆ X) (hz : z ∈ Y) (hu : u ∈ Z) :
    insert z (insert u S) ∩ X = S ∧ insert z (insert u S) ∩ Y = {z} ∧
      insert z (insert u S) ∩ Z = {u} := by
  have hzX : z ∉ X := fun h => disjoint_left.mp hXY h hz
  have huX : u ∉ X := fun h => disjoint_left.mp hXZ h hu
  have huY : u ∉ Y := fun h => disjoint_left.mp hYZ h hu
  have hzZ : z ∉ Z := fun h => disjoint_left.mp hYZ hz h
  refine ⟨?_, ?_, ?_⟩
  · ext w
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | rfl | hw, hwX⟩
      · exact absurd hwX hzX
      · exact absurd hwX huX
      · exact hw
    · intro hw
      exact ⟨Or.inr (Or.inr hw), hS hw⟩
  · ext w
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | hw, hwY⟩
      · rfl
      · exact absurd hwY huY
      · exact absurd hwY fun h => disjoint_left.mp hXY (hS hw) h
    · rintro rfl
      exact ⟨Or.inl rfl, hz⟩
  · ext w
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | hw, hwZ⟩
      · exact absurd hwZ hzZ
      · rfl
      · exact absurd hwZ fun h => disjoint_left.mp hXZ (hS hw) h
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), hu⟩

private theorem card_pairSets {X Y Z : Finset α} {M : Fin d → Finset α} (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (t : Fin d × Fin d × Fin d) :
    #(pairSets X Y Z M t) = (#(X ∩ M t.1)).choose 2 * #(Y ∩ M t.2.1) * #(Z ∩ M t.2.2) := by
  rw [pairSets, card_image_of_injOn, card_product, card_product, card_powersetCard, mul_assoc]
  rintro ⟨S, z, u⟩ hp ⟨S', z', u'⟩ hp' h
  simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard, mem_inter] at hp hp' h
  obtain ⟨h1, h2, h3⟩ := inter_insert_insert hXY hXZ hYZ (hp.1.1.trans inter_subset_left)
    hp.2.1.1 hp.2.2.1
  obtain ⟨h1', h2', h3'⟩ := inter_insert_insert hXY hXZ hYZ (hp'.1.1.trans inter_subset_left)
    hp'.2.1.1 hp'.2.2.1
  rw [h] at h1 h2 h3
  rw [h1.symm.trans h1', singleton_injective (h2.symm.trans h2'),
    singleton_injective (h3.symm.trans h3')]

private theorem card_biUnion_pairSets {X Y Z : Finset α} {M : Fin d → Finset α}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hM : Pairwise (Disjoint on M)) :
    #((triples d).biUnion (pairSets X Y Z M)) =
      ∑ t ∈ triples d, (#(X ∩ M t.1)).choose 2 * #(Y ∩ M t.2.1) * #(Z ∩ M t.2.2) := by
  rw [card_biUnion]
  · exact sum_congr rfl fun t _ => card_pairSets hXY hXZ hYZ t
  · intro t _ t' _ hne
    refine disjoint_left.mpr fun q hq hq' => hne ?_
    obtain ⟨S, ⟨hS, hS2⟩, z, hz, u, hu, rfl⟩ := mem_pairSets.mp hq
    obtain ⟨S', ⟨hS', -⟩, z', hz', u', hu', h⟩ := mem_pairSets.mp hq'
    obtain ⟨h1, h2, h3⟩ := inter_insert_insert hXY hXZ hYZ (hS.trans inter_subset_left)
      (mem_inter.mp hz).1 (mem_inter.mp hu).1
    obtain ⟨h1', h2', h3'⟩ := inter_insert_insert hXY hXZ hYZ (hS'.trans inter_subset_left)
      (mem_inter.mp hz').1 (mem_inter.mp hu').1
    rw [h] at h1' h2' h3'
    have key : ∀ {a b : Fin d} {w : α}, w ∈ M a → w ∈ M b → a = b := fun ha hb => by
      by_contra hab
      exact disjoint_left.mp (hM hab) ha hb
    obtain ⟨s, hs⟩ : S.Nonempty := card_pos.mp (by rw [hS2]; norm_num)
    have hs' : s ∈ S' := by rw [h1'.symm.trans h1]; exact hs
    rw [singleton_injective (h2'.symm.trans h2)] at hz'
    rw [singleton_injective (h3'.symm.trans h3)] at hu'
    exact Prod.ext (key (mem_inter.mp (hS hs)).2 (mem_inter.mp (hS' hs')).2)
      (Prod.ext (key (mem_inter.mp hz).2 (mem_inter.mp hz').2)
        (key (mem_inter.mp hu).2 (mem_inter.mp hu').2))

private theorem mem_biUnion_pairSets {X Y Z : Finset α} {M : Fin d → Finset α} {x y z u : α}
    (hxy : x ≠ y) {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hx : x ∈ X ∩ M i)
    (hy : y ∈ X ∩ M i) (hz : z ∈ Y ∩ M j) (hu : u ∈ Z ∩ M k) :
    ({x, y, z, u} : Finset α) ∈ (triples d).biUnion (pairSets X Y Z M) := by
  refine mem_biUnion.mpr ⟨(i, j, k), mem_triples.mpr ⟨hij, hik, hjk⟩,
    mem_pairSets.mpr ⟨{x, y}, ⟨?_, card_pair hxy⟩, z, hz, u, hu, ?_⟩⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hx
    · rw [mem_singleton.mp hw]
      exact hy
  · ext w
    simp only [mem_insert, mem_singleton]
    tauto

/-- For pairwise disjoint parts `![A, B, C] r`, `![A, B, C] s`, `![A, B, C] t` in the roles of
`X`, `Y`, `Z`, a member of the union of the sets `pairSets X Y Z M t` over the triples `t` is a
shared quartet. -/
private theorem mem_sharedQuartets_of_mem [Fintype α] {A B C : Finset α} {M : Fin d → Finset α}
    {r s t : Fin 3} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hXY : Disjoint (![A, B, C] r) (![A, B, C] s)) (hXZ : Disjoint (![A, B, C] r) (![A, B, C] t))
    (hYZ : Disjoint (![A, B, C] s) (![A, B, C] t)) {q : Finset α}
    (hq : q ∈ (triples d).biUnion (pairSets (![A, B, C] r) (![A, B, C] s) (![A, B, C] t) M)) :
    q ∈ sharedQuartets A B C M := by
  obtain ⟨τ, hτ, hq⟩ := mem_biUnion.mp hq
  obtain ⟨S, ⟨hS, hS2⟩, z, hz, u, hu, rfl⟩ := mem_pairSets.mp hq
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS2
  have hx := mem_inter.mp (hS (mem_insert_self x {y}))
  have hy := mem_inter.mp (hS (mem_insert_of_mem (mem_singleton_self y)))
  obtain ⟨hij, hik, hjk⟩ := mem_triples.mp hτ
  rw [mem_inter] at hz hu
  have hzu : z ≠ u := fun h => disjoint_left.mp hYZ hz.1 (h ▸ hu.1)
  have hzx : z ≠ x := fun h => disjoint_left.mp hXY (h ▸ hx.1) hz.1
  have hzy : z ≠ y := fun h => disjoint_left.mp hXY (h ▸ hy.1) hz.1
  have hux : u ≠ x := fun h => disjoint_left.mp hXZ (h ▸ hx.1) hu.1
  have huy : u ≠ y := fun h => disjoint_left.mp hXZ (h ▸ hy.1) hu.1
  simp only [sharedQuartets, mem_filter, quartets, mem_powersetCard]
  refine ⟨⟨subset_univ _, ?_⟩, x, y, z, u, ?_, ⟨r, s, t, hrs, hrt, hst, hx.1, hy.1, hz.1, hu.1⟩,
    ⟨τ.1, τ.2.1, τ.2.2, hij, hik, hjk, hx.2, hy.2, hz.2, hu.2⟩⟩
  · rw [card_insert_of_notMem (by simp [hzu, hzx, hzy]),
      card_insert_of_notMem (by simp [hux, huy]), card_pair hxy]
  · ext w
    simp only [mem_insert, mem_singleton]
    tauto

/-- The orderings of the three indices of `Fin 3`. -/
private theorem fin_three_cases {r s t : Fin 3} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    r = 0 ∧ s = 1 ∧ t = 2 ∨ r = 0 ∧ s = 2 ∧ t = 1 ∨ r = 1 ∧ s = 0 ∧ t = 2 ∨
      r = 1 ∧ s = 2 ∧ t = 0 ∨ r = 2 ∧ s = 0 ∧ t = 1 ∨ r = 2 ∧ s = 1 ∧ t = 0 := by
  revert r s t
  decide

private theorem mem_sharedQuartets_iff [Fintype α] {A B C : Finset α} {M : Fin d → Finset α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) {q : Finset α} :
    q ∈ sharedQuartets A B C M ↔ q ∈ (triples d).biUnion (pairSets A B C M) ∨
      q ∈ (triples d).biUnion (pairSets B A C M) ∨
        q ∈ (triples d).biUnion (pairSets C A B M) := by
  constructor
  · intro hq
    simp only [sharedQuartets, mem_filter, quartets, mem_powersetCard] at hq
    obtain ⟨⟨-, hq4⟩, x, y, z, u, rfl, ⟨r, s, t, hrs, hrt, hst, hxr, hyr, hzs, hut⟩,
      ⟨i, j, k, hij, hik, hjk, hxi, hyi, hzj, huk⟩⟩ := hq
    have hxy : x ≠ y := by
      rintro rfl
      rw [insert_idem] at hq4
      have : #({x, z, u} : Finset α) ≤ 3 := card_le_three
      omega
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := fin_three_cases hrs hrt hst
    · exact Or.inl (mem_biUnion_pairSets hxy hij hik hjk (mem_inter.mpr ⟨hxr, hxi⟩)
        (mem_inter.mpr ⟨hyr, hyi⟩) (mem_inter.mpr ⟨hzs, hzj⟩) (mem_inter.mpr ⟨hut, huk⟩))
    · rw [pair_comm z u]
      exact Or.inl (mem_biUnion_pairSets hxy hik hij hjk.symm (mem_inter.mpr ⟨hxr, hxi⟩)
        (mem_inter.mpr ⟨hyr, hyi⟩) (mem_inter.mpr ⟨hut, huk⟩) (mem_inter.mpr ⟨hzs, hzj⟩))
    · exact Or.inr (Or.inl (mem_biUnion_pairSets hxy hij hik hjk (mem_inter.mpr ⟨hxr, hxi⟩)
        (mem_inter.mpr ⟨hyr, hyi⟩) (mem_inter.mpr ⟨hzs, hzj⟩) (mem_inter.mpr ⟨hut, huk⟩)))
    · rw [pair_comm z u]
      exact Or.inr (Or.inl (mem_biUnion_pairSets hxy hik hij hjk.symm (mem_inter.mpr ⟨hxr, hxi⟩)
        (mem_inter.mpr ⟨hyr, hyi⟩) (mem_inter.mpr ⟨hut, huk⟩) (mem_inter.mpr ⟨hzs, hzj⟩)))
    · exact Or.inr (Or.inr (mem_biUnion_pairSets hxy hij hik hjk (mem_inter.mpr ⟨hxr, hxi⟩)
        (mem_inter.mpr ⟨hyr, hyi⟩) (mem_inter.mpr ⟨hzs, hzj⟩) (mem_inter.mpr ⟨hut, huk⟩)))
    · rw [pair_comm z u]
      exact Or.inr (Or.inr (mem_biUnion_pairSets hxy hik hij hjk.symm (mem_inter.mpr ⟨hxr, hxi⟩)
        (mem_inter.mpr ⟨hyr, hyi⟩) (mem_inter.mpr ⟨hut, huk⟩) (mem_inter.mpr ⟨hzs, hzj⟩)))
  · rintro (hq | hq | hq)
    · exact mem_sharedQuartets_of_mem (r := 0) (s := 1) (t := 2) (by decide) (by decide)
        (by decide) hAB hAC hBC hq
    · exact mem_sharedQuartets_of_mem (r := 1) (s := 0) (t := 2) (by decide) (by decide)
        (by decide) hAB.symm hBC hAC hq
    · exact mem_sharedQuartets_of_mem (r := 2) (s := 0) (t := 1) (by decide) (by decide)
        (by decide) hAC.symm hBC.symm hAB hq

/-- The traces of a member of a pair family on the three sets: two, one and one taxa. -/
private theorem card_inter_of_mem_biUnion {X Y Z : Finset α} {M : Fin d → Finset α}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) {q : Finset α}
    (hq : q ∈ (triples d).biUnion (pairSets X Y Z M)) :
    #(q ∩ X) = 2 ∧ #(q ∩ Y) = 1 ∧ #(q ∩ Z) = 1 := by
  obtain ⟨t, -, hq⟩ := mem_biUnion.mp hq
  obtain ⟨S, ⟨hS, hS2⟩, z, hz, u, hu, rfl⟩ := mem_pairSets.mp hq
  obtain ⟨h1, h2, h3⟩ := inter_insert_insert hXY hXZ hYZ (hS.trans inter_subset_left)
    (mem_inter.mp hz).1 (mem_inter.mp hu).1
  rw [h1, h2, h3, card_singleton, card_singleton]
  exact ⟨hS2, rfl, rfl⟩

private theorem card_sharedQuartets [Fintype α] {A B C : Finset α} {M : Fin d → Finset α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hM : Pairwise (Disjoint on M)) :
    #(sharedQuartets A B C M) =
      ∑ t ∈ triples d, (#(A ∩ M t.1)).choose 2 * #(B ∩ M t.2.1) * #(C ∩ M t.2.2) +
      ∑ t ∈ triples d, (#(B ∩ M t.1)).choose 2 * #(A ∩ M t.2.1) * #(C ∩ M t.2.2) +
      ∑ t ∈ triples d, (#(C ∩ M t.1)).choose 2 * #(A ∩ M t.2.1) * #(B ∩ M t.2.2) := by
  have hU : sharedQuartets A B C M = (triples d).biUnion (pairSets A B C M) ∪
      (triples d).biUnion (pairSets B A C M) ∪ (triples d).biUnion (pairSets C A B M) := by
    ext q
    rw [mem_sharedQuartets_iff hAB hAC hBC, mem_union, mem_union, or_assoc]
  have h12 : Disjoint ((triples d).biUnion (pairSets A B C M))
      ((triples d).biUnion (pairSets B A C M)) := disjoint_left.mpr fun q h h' => by
    have := (card_inter_of_mem_biUnion hAB hAC hBC h).1
    have := (card_inter_of_mem_biUnion hAB.symm hBC hAC h').2.1
    omega
  have h13 : Disjoint ((triples d).biUnion (pairSets A B C M))
      ((triples d).biUnion (pairSets C A B M)) := disjoint_left.mpr fun q h h' => by
    have := (card_inter_of_mem_biUnion hAB hAC hBC h).1
    have := (card_inter_of_mem_biUnion hAC.symm hBC.symm hAB h').2.1
    omega
  have h23 : Disjoint ((triples d).biUnion (pairSets B A C M))
      ((triples d).biUnion (pairSets C A B M)) := disjoint_left.mpr fun q h h' => by
    have := (card_inter_of_mem_biUnion hAB.symm hBC hAC h).1
    have := (card_inter_of_mem_biUnion hAC.symm hBC.symm hAB h').2.2
    omega
  rw [hU, card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩),
    card_union_of_disjoint h12, card_biUnion_pairSets hAB hAC hBC hM,
    card_biUnion_pairSets hAB.symm hBC hAC hM, card_biUnion_pairSets hAC.symm hBC.symm hAB hM]

/-! ### The main statement -/

/-- **Closed form and quartet count of the quartet-intersection score.** Let $L$ be a finite set
of taxa, let $A$, $B$, $C \subseteq L$ be pairwise disjoint (a tripartition
$T = (A \mid B \mid C)$) and let $M_1, \dots, M_d \subseteq L$ be pairwise disjoint (the parts of
a node $M$ of degree $d$ of a gene tree); parts may be empty, and neither family need cover $L$.
Write $a_i = |A \cap M_i|$, $b_i = |B \cap M_i|$ and $c_i = |C \cap M_i|$, and let
$\mathrm{QI}(T, M)$ be the rational number obtained by adding up
$\frac{a_i + b_j + c_k - 3}{2} a_i b_j c_k$ over the ordered triples $(i, j, k)$ of pairwise
distinct indices. Then, for all indices $i$, $j$, $k$, this summand equals the natural number

$$\binom{a_i}{2} b_j c_k + a_i \binom{b_j}{2} c_k + a_i b_j \binom{c_k}{2};$$

$\mathrm{QI}(T, M)$ equals the number of four-element sets $\{x, y, z, u\} \subseteq L$ such that
$x$ and $y$ lie in one part of $T$ and in one part of $M$, while $z$ and $u$ lie in the two other
parts of $T$, one in each, and in two further distinct parts of $M$ (both nodes induce the
quartet topology $xy \mid zu$ in the same way); and, with $S_a = \sum_i a_i$,
$S_{a,b} = \sum_i a_i b_i$ and $S_b$, $S_c$, $S_{a,c}$, $S_{b,c}$ defined in the same way,

$$\begin{aligned}
\mathrm{QI}(T, M) = {} & \sum_i \binom{a_i}{2} \big[(S_b - b_i)(S_c - c_i) - S_{b,c} + b_i c_i\big]
\\ & + \sum_i \binom{b_i}{2} \big[(S_a - a_i)(S_c - c_i) - S_{a,c} + a_i c_i\big]
\\ & + \sum_i \binom{c_i}{2} \big[(S_a - a_i)(S_b - b_i) - S_{a,b} + a_i b_i\big],
\end{aligned}$$

where every sum runs over the $d$ indices.

Source: the score is [C. Zhang, M. Rabiee, E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial
time species tree reconstruction from partially resolved gene trees* (Methods,
Eq. (4))][zhang2018astral] and the closed form is
[C. Zhang, M. Rabiee, E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial time species tree
reconstruction from partially resolved gene trees* (Methods, "Efficient handling of Polytomies",
proof of Lemma 1, Eqs. (5)–(6))][zhang2018astral], both stated there for a tripartition and
the partition of an internal node of a gene tree (Methods, "Notations and definitions"). The
identity for the summands and the count are stated, for partitions, on the ATLAS roadmap page
*Linear-time scoring of a tripartition against a polytomy*. The proofs of the identity, the count
and the closed form are derived here, for any pairwise disjoint families, empty parts included.
The source describes the score as twice the count of quartet topologies shared by a tree whose one
internal node is $T$ and a tree whose one internal node is $M$ (text after Eq. (4), and
Lemma 1). -/
theorem quartetIntersectionScore_eq_card_and_closed_form [Fintype α] {A B C : Finset α}
    {M : Fin d → Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hM : Pairwise (Disjoint on M)) :
    (∀ i j k, ((#(A ∩ M i) + #(B ∩ M j) + #(C ∩ M k) - 3 : ℚ) / 2) * #(A ∩ M i) *
        #(B ∩ M j) * #(C ∩ M k) =
      ((#(A ∩ M i)).choose 2 * #(B ∩ M j) * #(C ∩ M k) +
        #(A ∩ M i) * (#(B ∩ M j)).choose 2 * #(C ∩ M k) +
        #(A ∩ M i) * #(B ∩ M j) * (#(C ∩ M k)).choose 2 : ℕ)) ∧
    quartetIntersectionScore A B C M = #(sharedQuartets A B C M) ∧
    quartetIntersectionScore A B C M =
      ∑ i, ((#(A ∩ M i)).choose 2 : ℚ) *
        ((∑ j, (#(B ∩ M j) : ℚ) - #(B ∩ M i)) * (∑ j, (#(C ∩ M j) : ℚ) - #(C ∩ M i)) -
          ∑ j, (#(B ∩ M j) : ℚ) * #(C ∩ M j) + #(B ∩ M i) * #(C ∩ M i)) +
      ∑ i, ((#(B ∩ M i)).choose 2 : ℚ) *
        ((∑ j, (#(A ∩ M j) : ℚ) - #(A ∩ M i)) * (∑ j, (#(C ∩ M j) : ℚ) - #(C ∩ M i)) -
          ∑ j, (#(A ∩ M j) : ℚ) * #(C ∩ M j) + #(A ∩ M i) * #(C ∩ M i)) +
      ∑ i, ((#(C ∩ M i)).choose 2 : ℚ) *
        ((∑ j, (#(A ∩ M j) : ℚ) - #(A ∩ M i)) * (∑ j, (#(B ∩ M j) : ℚ) - #(B ∩ M i)) -
          ∑ j, (#(A ∩ M j) : ℚ) * #(B ∩ M j) + #(A ∩ M i) * #(B ∩ M i)) := by
  refine ⟨fun i j k => summand_eq _ _ _, ?_, ?_⟩
  · rw [quartetIntersectionScore_eq_sum_triples, card_sharedQuartets hAB hAC hBC hM]
    push_cast
    rfl
  · rw [quartetIntersectionScore_eq_sum_triples,
      sum_triples_choose_eq (fun i => #(A ∩ M i)) (fun i => #(B ∩ M i)) (fun i => #(C ∩ M i)),
      sum_triples_choose_eq (fun i => #(B ∩ M i)) (fun i => #(A ∩ M i)) (fun i => #(C ∩ M i)),
      sum_triples_choose_eq (fun i => #(C ∩ M i)) (fun i => #(A ∩ M i)) (fun i => #(B ∩ M i))]

end Domains.Biology.Phylogenetics.TripartitionQuartetScore
