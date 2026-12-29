/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.RealExpRAM
public import Domains.Biology.Phylogenetics.TripartitionQuartetScore

/-!
# Linear-time evaluation of the quartet-intersection score and of the weight

The quartet-intersection score $\mathrm{QI}(T, M)$ of a tripartition $T = (A \mid B \mid C)$ and a
node $M$ with parts $M_1, \dots, M_d$ is computed from $d$ and the numbers $a_i = |A \cap M_i|$,
$b_i = |B \cap M_i|$, $c_i = |C \cap M_i|$ by one program of the unit-cost real RAM
`Cslib.Computability.RealExpRAM`, which charges one step for each executed instruction, real
arithmetic included, within a number of steps that is at most and at least linear in $d$. The
degrees of the internal nodes of $k$ gene trees with at most $n$ taxa each sum to $O(nk)$, and the
weight $w(T)$ of a tripartition against $k$ gene trees on $n$ taxa is computed in $O(nk)$ steps on
the same machine. The memory inputs are
`Domains.Biology.Phylogenetics.TripartitionQuartetScore.ramInput` and
`Domains.Biology.Phylogenetics.TripartitionQuartetScore.EncodesForest`; the closed form of the
score and the count of the quartets it scores are proved in
`Domains.Biology.Phylogenetics.TripartitionQuartetScore`.

## References

* [C. Zhang, M. Rabiee, E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial time species tree
  reconstruction from partially resolved gene trees* (Methods, "Efficient handling of
  Polytomies", Lemma 1 and its proof, Eqs. (5)–(6), and Corollary 2 and the sentence before
  it)][zhang2018astral]
-/

public section

namespace Domains.Biology.Phylogenetics.TripartitionQuartetScore

open Finset Cslib.Computability
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (internalNodes)

/-- **Linear-time evaluation of the quartet-intersection score.** There are a program of the
unit-cost real RAM and natural numbers $K$ and $c \ge 1$ such that, for every natural number $d$
and all finite sets $A$, $B$, $C$ and $M_1, \dots, M_d$ of taxa, the program, started at its first
instruction on the memory in which cell $0$ holds $d$, cells $3i - 2$, $3i - 1$ and $3i$ hold
$a_i = |A \cap M_i|$, $b_i = |B \cap M_i|$ and $c_i = |C \cap M_i|$ for $i = 1, \dots, d$, and
every other cell holds $0$:

* halts within $K (d + 1)$ steps, its final halt included, with the quartet-intersection score
  $\mathrm{QI}(T, M)$ of $T = (A \mid B \mid C)$ and the node $M$ with parts $M_1, \dots, M_d$ in
  cell $0$: the sum of $\frac{a_i + b_j + c_k - 3}{2} a_i b_j c_k$ over the ordered triples
  $(i, j, k)$ of pairwise distinct indices among $1, \dots, d$;
* does not halt within $t$ steps for any $t$ with $c t < d$: for $d \ge 1$ it takes at least
  $d / c$ steps, and for $d = 0$ this condition is empty.

Both bounds concern this one program; the second is not a lower bound for every program that
computes the score.

The unit-cost real RAM has cells indexed by the natural numbers, each holding a real number, and
each executed instruction is one step: loading a natural-number literal into a cell, reading or
writing a cell whose address is the natural number held in another cell (a run that reads or
writes through a cell not holding a natural number does not halt), adding, subtracting,
multiplying or dividing the real numbers held in two cells (with $x / 0 = 0$), taking an
exponential, a comparison branch, and halting. The steps count exact real arithmetic at unit cost;
this is not a bound on bit complexity.

Source: [C. Zhang, M. Rabiee, E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial time species tree
reconstruction from partially resolved gene trees* (Methods, "Efficient handling of Polytomies",
Lemma 1, and Eqs. (5)–(6) in its proof)][zhang2018astral], which states
that the score is computed in $\Theta(d)$ time, using the numbers $a_i$, $b_i$, $c_i$, and fixes
no machine model; the machine, the memory layout and the output cell are introduced here, and the
statement gives the two bounds of $\Theta(d)$ for one program. -/
theorem_wanted quartetIntersectionScore_linear_unit_cost :
    ∃ (code : List RealExpRAM.Instruction) (K c : ℕ), 0 < c ∧
      ∀ (α : Type) [DecidableEq α] (d : ℕ) (A B C : Finset α) (M : Fin d → Finset α),
        (∃ mem, RealExpRAM.run code (K * (d + 1)) 0 (ramInput A B C M) = some mem ∧
          OutputsScore A B C M mem) ∧
        ∀ t : ℕ, c * t < d → RealExpRAM.run code t 0 (ramInput A B C M) = none

/-- **Total degree of rooted gene trees and linear-time evaluation of the weight.**

1. There is a natural number $c$ such that, for all natural numbers $n$ and $k$ and all gene trees
   $g = 0, \dots, k - 1$, the $g$-th on a set $L_g$ of at most $n$ taxa and given rooted by its
   clusters $H_g$ (a hierarchy on $L_g$: the leaf sets below its nodes), the degrees of their
   internal nodes sum to at most $c n k$. The degree of the internal node with cluster $X$ of
   tree $g$ is its number of parts: the clusters of its children and, unless $X = L_g$, the set
   $L_g \setminus X$.
2. There are a program of the unit-cost real RAM and a natural number $K$ such that, for all
   natural numbers $n$ and $k$, all pairwise disjoint sets $A$, $B$, $C$ of the taxa
   $0, \dots, n - 1$, and all gene trees $g = 0, \dots, k - 1$ on sets $L_g$ of these taxa, given
   rooted by their clusters $H_g$, the program, started at its first instruction on any memory
   that encodes them, halts within $K (n k + 1)$ steps, its final halt included, with the weight
   $w(T)$ of $T = (A \mid B \mid C)$ against the trees in cell $0$: the sum, over the trees and
   their internal nodes, of half the quartet-intersection score of $T$ and the parts at the node.
   A memory encodes them when cells $64$ and $65$ hold $n$ and $k$, cell $66 + x$ holds $1$, $2$
   or $3$ when the taxon $x$ lies in $A$, $B$ or $C$ and $0$ otherwise, and the trees follow one
   another from cell $66 + n$, tree $g$ as its number $m_g = |H_g|$ of nodes followed by two cells
   for each node $j$ in some numbering $0, \dots, m_g - 1$: its parent pointer ($0$ for the root,
   $p + 1$ for a child of node $p$) and its leaf label ($x + 1$ for the leaf of the taxon $x$, $0$
   for an internal node). Cells below $64$ are free as work registers, and no other cell is
   constrained.

The unit-cost real RAM has cells indexed by the natural numbers, each holding a real number, and
each executed instruction is one step: loading a natural-number literal into a cell, reading or
writing a cell whose address is the natural number held in another cell (a run that reads or
writes through a cell not holding a natural number does not halt), adding, subtracting,
multiplying or dividing the real numbers held in two cells (with $x / 0 = 0$), taking an
exponential, a comparison branch, and halting. The steps count exact real arithmetic at unit cost;
this is not a bound on bit complexity.

Source: [C. Zhang, M. Rabiee, E. Sayyari and S. Mirarab, *ASTRAL-III: polynomial time species tree
reconstruction from partially resolved gene trees* (Methods, "Efficient handling of Polytomies",
Corollary 2 and the sentence before it)][zhang2018astral], which states
that the total degree of $k$ gene trees with $n$ leaves each is $O(nk)$ and that $w(T)$ is
computed in $O(nk)$ time, and fixes no machine model and no encoding of the gene trees; the rooted
representation of the gene trees by their clusters, the machine, the memory layout and the output
cell are introduced here, and the statement keeps the two upper bounds of the source. -/
theorem_wanted forestWeight_degree_sum_and_unit_cost :
    (∃ c : ℕ, ∀ (α : Type) [DecidableEq α] (n k : ℕ) (L : Fin k → Finset α)
        (H : Fin k → Finset (Finset α)), (∀ g, IsHierarchy (L g) (H g)) → (∀ g, #(L g) ≤ n) →
        ∑ g, ∑ X ∈ internalNodes (H g), #(nodeParts (L g) (H g) X) ≤ c * (n * k)) ∧
    ∃ (code : List RealExpRAM.Instruction) (K : ℕ), ∀ (n k : ℕ) (A B C : Finset (Fin n))
      (L : Fin k → Finset (Fin n)) (H : Fin k → Finset (Finset (Fin n))) (mem : ℕ → ℝ),
      Disjoint A B → Disjoint A C → Disjoint B C → (∀ g, IsHierarchy (L g) (H g)) →
      EncodesForest mem A B C L H →
      ∃ out, RealExpRAM.run code (K * (n * k + 1)) 0 mem = some out ∧
        out 0 = forestWeight A B C L H

end Domains.Biology.Phylogenetics.TripartitionQuartetScore
