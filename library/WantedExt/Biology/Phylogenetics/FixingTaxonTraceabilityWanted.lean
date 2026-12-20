/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.RealExpRAM
public import Domains.Biology.Phylogenetics.FixingTaxonTraceability
public import Mathlib.Data.Rat.Floor

/-! # Decisive collections: the four-way partition property, bounds, comparisons and running time

A collection $Y_1, \dots, Y_k$ of subsets of a finite set $X$ of $n$ taxa is phylogenetically
decisive (`Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness.IsDecisive`) when the induced
subtrees on $Y_1, \dots, Y_k$ determine each binary phylogenetic $X$-tree. The statements below
count the four-element subsets of $X$ contained in some $Y_j$
(`Domains.Biology.Phylogenetics.FixingTaxonTraceability.coveredTuples`).

- `isDecisive_of_forall_exists_inter_nonempty`: a collection that meets every partition of $X$
  into four nonempty blocks, some $Y_j$ containing a taxon of each block, is phylogenetically
  decisive (the converse of
  `Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness.exists_inter_nonempty_of_isDecisive`).
- `ceil_choose_three_div_four_add_two_le_card_coveredTuples` and
  `exists_isDecisive_card_coveredTuples_le`: for $n \ge 6$, the least number $\hat k(n)$ of such
  sets in a phylogenetically decisive collection satisfies
  $\lceil \binom{n}{3}/4 \rceil + 2 \le \hat k(n) \le \binom{n-1}{3} - 1$.
- `not_isDecisive_and_not_isFixingTaxonTraceable_of_card_lt`: for $n \ge 6$, a collection with
  fewer than $\lceil \binom{n}{3}/4 \rceil + 2$ such sets fails to be phylogenetically decisive
  and fails to be fixing taxon traceable.
- `isDecisive_iff_isFixingTaxonTraceable_of_card_lt`: a collection with fewer than
  $\lceil \binom{n}{3}/4 \rceil + 2$ such sets is phylogenetically decisive just when it is fixing
  taxon traceable.
- `exists_isDecisive_not_isFixingTaxonTraceable`: for $n \ge 6$, some phylogenetically decisive
  collection with exactly $\binom{n}{4} - 3n + 13$ such sets fails to be fixing taxon traceable,
  and becomes fixing taxon traceable when any further set of four taxa is added to it.
- `isFixingTaxonTraceable_unit_cost`: for a fixed $c \ge 1$, a program of the unit-cost real
  random-access machine `Cslib.Computability.RealExpRAM` decides fixing taxon $c$-traceability of
  $k$ subsets of $n \ge c$ taxa in $O(\binom{n}{c} \max\{k, n^2\})$ steps.

## References

- [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability: Introducing a
  class of phylogenetically decisive collections of taxon sets* (Definition 2.1, Theorem 2.3,
  Proposition 3.14, Algorithms 1, 2 and 3, Theorems 3.20 and 3.22, Remark 6,
  Corollary 3.21)][fischer2025perfect].
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.FixingTaxonTraceabilityWanted

open Cslib.Computability
open Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness
open Domains.Biology.Phylogenetics.FixingTaxonTraceability

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The four-way partition property gives decisiveness.** Let $X$ be a finite set of $n$ taxa
and $Y_1, \dots, Y_k$ subsets of $X$. A binary phylogenetic $X$-tree is a finite tree whose leaves,
the vertices of degree $1$, are labelled bijectively by $X$ and whose other vertices have degree
$3$; two such trees are equal when a graph isomorphism maps each leaf to the leaf with the same
label. Removing an edge splits the taxa into two sides, a split of the tree. For $Y \subseteq X$
with at least two taxa, the induced subtree $T|_Y$ is the binary phylogenetic $Y$-tree whose
splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits $A$, $X \setminus A$ of $T$ with
both parts nonempty; for fewer than two taxa, $T|_Y = T'|_Y$ holds for all $T$ and $T'$. The
collection is phylogenetically decisive when any two binary phylogenetic $X$-trees $T$ and $T'$
with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. If for all nonempty, pairwise disjoint sets
$A$, $B$, $C$, $D$ of taxa with union $X$ some $Y_j$ contains a taxon of $A$, one of $B$, one of
$C$ and one of $D$, then the collection is phylogenetically decisive. For $n \le 3$ there are no
such four sets, and every collection is phylogenetically decisive.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 2.3)][fischer2025perfect], its "if" direction, with decisiveness as in Definition 2.1
there and $T|_Y$ obtained from $T$ by deleting the taxa outside $Y$ and suppressing the vertices
of degree two. -/
theorem_wanted isDecisive_of_forall_exists_inter_nonempty {k : ℕ} {Y : Fin k → Finset X}
    (h : ∀ A B C D : Finset X, A.Nonempty → B.Nonempty → C.Nonempty → D.Nonempty →
      Disjoint A B → Disjoint A C → Disjoint A D → Disjoint B C → Disjoint B D →
      Disjoint C D → A ∪ B ∪ C ∪ D = Finset.univ →
      ∃ j, (Y j ∩ A).Nonempty ∧ (Y j ∩ B).Nonempty ∧ (Y j ∩ C).Nonempty ∧ (Y j ∩ D).Nonempty) :
    IsDecisive Y

/-- **A lower bound on the quadruples of a decisive collection.** Let $X$ be a finite set of
$n \ge 6$ taxa and $Y_1, \dots, Y_k$ subsets of $X$. A binary phylogenetic $X$-tree is a finite
tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$ and whose other
vertices have degree $3$; two such trees are equal when a graph isomorphism maps each leaf to the
leaf with the same label. Removing an edge splits the taxa into two sides, a split of the tree.
For $Y \subseteq X$ with at least two taxa, the induced subtree $T|_Y$ is the binary phylogenetic
$Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits $A$,
$X \setminus A$ of $T$ with both parts nonempty; for fewer than two taxa, $T|_Y = T'|_Y$ holds for
all $T$ and $T'$. The collection is phylogenetically decisive when any two binary phylogenetic
$X$-trees $T$ and $T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. If the collection is
phylogenetically decisive, then at least $\lceil \binom{n}{3}/4 \rceil + 2$ of the four-element
subsets of $X$ are contained in some $Y_j$.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 3.20, first inequality)][fischer2025perfect], which states it for the least number
$\hat k(n)$ of quadruples that a phylogenetically decisive collection on $n \ge 6$ taxa can
contain, with decisiveness as in Definition 2.1 there and $T|_Y$ obtained from $T$ by deleting the
taxa outside $Y$ and suppressing the vertices of degree two. -/
theorem_wanted ceil_choose_three_div_four_add_two_le_card_coveredTuples
    (hn : 6 ≤ Fintype.card X) {k : ℕ} {Y : Fin k → Finset X} (hY : IsDecisive Y) :
    ⌈((Fintype.card X).choose 3 : ℚ) / 4⌉₊ + 2 ≤ (coveredTuples Y 4).card

/-- **A decisive collection with few quadruples.** Let $X$ be a finite set of $n \ge 6$ taxa. For
subsets $Y_1, \dots, Y_k$ of $X$: a binary phylogenetic $X$-tree is a finite tree whose leaves, the
vertices of degree $1$, are labelled bijectively by $X$ and whose other vertices have degree $3$;
two such trees are equal when a graph isomorphism maps each leaf to the leaf with the same label.
Removing an edge splits the taxa into two sides, a split of the tree. For $Y \subseteq X$ with at
least two taxa, the induced subtree $T|_Y$ is the binary phylogenetic $Y$-tree whose splits are
the pairs $A \cap Y$, $Y \setminus A$ for the splits $A$, $X \setminus A$ of $T$ with both parts
nonempty; for fewer than two taxa, $T|_Y = T'|_Y$ holds for all $T$ and $T'$. The collection is
phylogenetically decisive when any two binary phylogenetic $X$-trees $T$ and $T'$ with
$T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. Some phylogenetically decisive collection has at
most $\binom{n-1}{3} - 1$ four-element subsets of $X$ contained in one of its members.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 3.20, second inequality, and Algorithm 2)][fischer2025perfect], which states it for the
least number $\hat k(n)$ of quadruples that a phylogenetically decisive collection on $n \ge 6$
taxa can contain and builds a decisive collection of exactly $\binom{n-1}{3} - 1$ quadruples,
with decisiveness as in Definition 2.1 there and $T|_Y$ obtained from $T$ by deleting the taxa
outside $Y$ and suppressing the vertices of degree two. -/
theorem_wanted exists_isDecisive_card_coveredTuples_le (hn : 6 ≤ Fintype.card X) :
    ∃ (k : ℕ) (Y : Fin k → Finset X),
      IsDecisive Y ∧ (coveredTuples Y 4).card ≤ (Fintype.card X - 1).choose 3 - 1

/-- **Few covered quadruples rule out decisiveness and traceability.** Let $X$ be a finite set of
$n \ge 6$ taxa and $Y_1, \dots, Y_k$ subsets of $X$. A binary phylogenetic $X$-tree is a finite
tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$ and whose other
vertices have degree $3$; two such trees are equal when a graph isomorphism maps each leaf to the
leaf with the same label. Removing an edge splits the taxa into two sides, a split of the tree.
For $Y \subseteq X$ with at least two taxa, the induced subtree $T|_Y$ is the binary phylogenetic
$Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits $A$,
$X \setminus A$ of $T$ with both parts nonempty; for fewer than two taxa, $T|_Y = T'|_Y$ holds for
all $T$ and $T'$. The collection is phylogenetically decisive when any two binary phylogenetic
$X$-trees $T$ and $T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. A cross quadruple is a
set of four taxa contained in no $Y_j$. The collection is fixing taxon traceable when every cross
quadruple $C$ is fixing taxon resolvable: some taxon $x \notin C$ makes each of the four sets
$C_y = (C \setminus \{y\}) \cup \{x\}$, $y \in C$, either lie in some $Y_j$, or have a fixing taxon
$z \notin C_y$ (each set $(C_y \setminus \{w\}) \cup \{z\}$, $w \in C_y$, lies in some $Y_j$), or be
the last member of a sequence $C'_1, \dots, C'_l$ ($l \ge 2$) of sets of four taxa in which each
$C'_i$ lies in none of $Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$
such that each set $(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets.
If fewer than $\lceil \binom{n}{3}/4 \rceil + 2$ of the four-element subsets of $X$ are contained
in some $Y_j$, then the collection fails to be phylogenetically decisive and fails to be fixing
taxon traceable.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Corollary 3.21, first statement)][fischer2025perfect], with decisiveness as in Definition 2.1
there and $T|_Y$ obtained from $T$ by deleting the taxa outside $Y$ and suppressing the vertices
of degree two; it is stated there without a bound on $n$, and $n \ge 6$ is the setting of
Theorem 3.20, on which it rests there. -/
theorem_wanted not_isDecisive_and_not_isFixingTaxonTraceable_of_card_lt
    (hn : 6 ≤ Fintype.card X) {k : ℕ} {Y : Fin k → Finset X}
    (h : (coveredTuples Y 4).card < ⌈((Fintype.card X).choose 3 : ℚ) / 4⌉₊ + 2) :
    ¬ IsDecisive Y ∧ ¬ IsFixingTaxonTraceable Y 4

/-- **Below the quadruple bound, decisiveness and traceability coincide.** Let $X$ be a finite set
of $n$ taxa and $Y_1, \dots, Y_k$ subsets of $X$. A binary phylogenetic $X$-tree is a finite
tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$ and whose other
vertices have degree $3$; two such trees are equal when a graph isomorphism maps each leaf to the
leaf with the same label. Removing an edge splits the taxa into two sides, a split of the tree.
For $Y \subseteq X$ with at least two taxa, the induced subtree $T|_Y$ is the binary phylogenetic
$Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits $A$,
$X \setminus A$ of $T$ with both parts nonempty; for fewer than two taxa, $T|_Y = T'|_Y$ holds for
all $T$ and $T'$. The collection is phylogenetically decisive when any two binary phylogenetic
$X$-trees $T$ and $T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. A cross quadruple is a
set of four taxa contained in no $Y_j$. The collection is fixing taxon traceable when every cross
quadruple $C$ is fixing taxon resolvable: some taxon $x \notin C$ makes each of the four sets
$C_y = (C \setminus \{y\}) \cup \{x\}$, $y \in C$, either lie in some $Y_j$, or have a fixing taxon
$z \notin C_y$ (each set $(C_y \setminus \{w\}) \cup \{z\}$, $w \in C_y$, lies in some $Y_j$), or be
the last member of a sequence $C'_1, \dots, C'_l$ ($l \ge 2$) of sets of four taxa in which each
$C'_i$ lies in none of $Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$
such that each set $(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets.
If fewer than $\lceil \binom{n}{3}/4 \rceil + 2$ of the four-element subsets of $X$ are contained
in some $Y_j$, then the collection is phylogenetically decisive just when it is fixing taxon
traceable.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Corollary 3.21, last statement, for its first case, and Remark 6 for $n = 4$ and
$n = 5$)][fischer2025perfect], with decisiveness as in Definition 2.1 there and $T|_Y$ obtained
from $T$ by deleting the taxa outside $Y$ and suppressing the vertices of degree two. -/
theorem_wanted isDecisive_iff_isFixingTaxonTraceable_of_card_lt {k : ℕ} {Y : Fin k → Finset X}
    (h : (coveredTuples Y 4).card < ⌈((Fintype.card X).choose 3 : ℚ) / 4⌉₊ + 2) :
    IsDecisive Y ↔ IsFixingTaxonTraceable Y 4

/-- **A decisive collection without fixing taxon traceability.** Fix a finite set $X$ of
$n \ge 6$ taxa. For subsets $Y_1, \dots, Y_k$ of $X$: a binary phylogenetic $X$-tree is a finite
tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$ and whose other
vertices have degree $3$; two such trees are equal when a graph isomorphism maps each leaf to the
leaf with the same label. Removing an edge splits the taxa into two sides, a split of the tree.
For $Y \subseteq X$ with at least two taxa, the induced subtree $T|_Y$ is the binary phylogenetic
$Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits $A$,
$X \setminus A$ of $T$ with both parts nonempty; for fewer than two taxa, $T|_Y = T'|_Y$ holds for
all $T$ and $T'$. The collection is phylogenetically decisive when any two binary phylogenetic
$X$-trees $T$ and $T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. A cross quadruple is a
set of four taxa contained in no $Y_j$. The collection is fixing taxon traceable when every cross
quadruple $C$ is fixing taxon resolvable: some taxon $x \notin C$ makes each of the four sets
$C_y = (C \setminus \{y\}) \cup \{x\}$, $y \in C$, either lie in some $Y_j$, or have a fixing taxon
$z \notin C_y$ (each set $(C_y \setminus \{w\}) \cup \{z\}$, $w \in C_y$, lies in some $Y_j$), or be
the last member of a sequence $C'_1, \dots, C'_l$ ($l \ge 2$) of sets of four taxa in which each
$C'_i$ lies in none of $Y_1, \dots, Y_k, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$
such that each set $(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets.
Some phylogenetically decisive collection $Y_1, \dots, Y_k$ that fails to be fixing taxon
traceable has exactly $\binom{n}{4} - 3n + 13$ four-element subsets of $X$ contained in one of
its members, and for every four-element set $Q \subseteq X$ contained in none of its members, the
collection $Q, Y_1, \dots, Y_k$ is fixing taxon traceable.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Theorem 3.22 and Algorithm 3)][fischer2025perfect], with decisiveness as in Definition 2.1 there
and $T|_Y$ obtained from $T$ by deleting the taxa outside $Y$ and suppressing the vertices of
degree two. -/
theorem_wanted exists_isDecisive_not_isFixingTaxonTraceable (hn : 6 ≤ Fintype.card X) :
    ∃ (k : ℕ) (Y : Fin k → Finset X), IsDecisive Y ∧ ¬ IsFixingTaxonTraceable Y 4 ∧
      (coveredTuples Y 4).card + 3 * Fintype.card X = (Fintype.card X).choose 4 + 13 ∧
      ∀ Q : Finset X, Q.card = 4 → Q ∉ coveredTuples Y 4 →
        IsFixingTaxonTraceable (Fin.cons Q Y : Fin (k + 1) → Finset X) 4

/-- **Deciding fixing taxon $c$-traceability in $O(\binom{n}{c} \max\{k, n^2\})$ steps.** Fix a
natural number $c \ge 1$. For $n \ge c$, let $X = \{0, \dots, n - 1\}$ be a set of $n$ taxa and
$Y_0, \dots, Y_{k-1}$ subsets of $X$. A cross $c$-tuple is a set of $c$ taxa contained in no
$Y_j$. The collection is fixing taxon $c$-traceable when every cross $c$-tuple $C$ is fixing taxon
resolvable: some taxon $x \notin C$ makes each of the sets $C_y = (C \setminus \{y\}) \cup \{x\}$,
$y \in C$, either lie in some $Y_j$, or have a fixing taxon $z \notin C_y$ (each set
$(C_y \setminus \{w\}) \cup \{z\}$, $w \in C_y$, lies in some $Y_j$), or be the last member of a
sequence $C'_1, \dots, C'_l$ ($l \ge 2$) of $c$-element sets in which each $C'_i$ lies in none of
$Y_0, \dots, Y_{k-1}, C'_1, \dots, C'_{i-1}$ and has a taxon $x_i \notin C'_i$ such that each set
$(C'_i \setminus \{w\}) \cup \{x_i\}$, $w \in C'_i$, lies in one of these sets.

A program is a finite list of instructions for a machine whose registers, numbered
$0, 1, 2, \dots$, hold real numbers: load a natural number into a register; copy a register into,
or out of, the register whose number another register holds; add, subtract, multiply or divide
two registers; take the exponential of a register; jump according to a comparison of two
registers; halt. A quotient by $0$ is $0$, a copy through a register whose value is not a natural
number fails, and every executed instruction is one step. The program receives the collection in
its registers: register $0$ holds $n$, register $1$ holds $k$, register $2 + jn + t$ holds $1$ if
$t \in Y_j$ and $0$ otherwise, for $0 \le j < k$ and $0 \le t < n$, and all other registers hold
$0$. Then some program and some constant $C$, both depending only on $c$, have this property: for
all $n \ge c$, all $k$ and all subsets $Y_0, \dots, Y_{k-1}$ of $X$, the program, started at its
first instruction, halts within $C \binom{n}{c} \max\{k, n^2\}$ steps, and register $0$ then holds
$1$ if the collection is fixing taxon $c$-traceable and $0$ otherwise.

Source: [M. Fischer and J. Pott, *Perfect taxon sampling and fixing taxon traceability:
Introducing a class of phylogenetically decisive collections of taxon sets*
(Proposition 3.14 and Algorithm 1)][fischer2025perfect], stated there for $n \ge c \ge 1$ with the
bound $O(n^c \max\{k, n^2\})$; its proof counts $\binom{n}{c}(k + 2n^2 + 2n)$ steps, taking each
test of whether a $c$-element set lies in a given $Y_j$ and each look-up of whether a $c$-element
set is already resolved as one step. Here every executed instruction is a step, and the constant
may depend on $c$. -/
theorem_wanted isFixingTaxonTraceable_unit_cost {c : ℕ} (hc : 1 ≤ c) :
    ∃ (code : List RealExpRAM.Instruction) (C : ℕ), ∀ n k : ℕ, c ≤ n →
      ∀ Y : Fin k → Finset (Fin n), ∃ mem,
        RealExpRAM.run code (C * n.choose c * max k (n ^ 2)) 0
            (fun a => if a = 0 then (n : ℝ) else if a = 1 then (k : ℝ) else
              if ∃ (j : Fin k) (t : Fin n), a = 2 + j.1 * n + t.1 ∧ t ∈ Y j then 1 else 0) =
          some mem ∧
        (mem 0 = 1 ↔ IsFixingTaxonTraceable Y c) ∧ (mem 0 = 0 ∨ mem 0 = 1)

end WantedExt.Biology.Phylogenetics.FixingTaxonTraceabilityWanted
