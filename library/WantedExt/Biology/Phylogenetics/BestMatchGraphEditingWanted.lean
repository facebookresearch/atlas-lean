/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.RealExpRAM
public import Domains.Biology.Phylogenetics.BestMatchGraphEditing
public import Domains.Biology.Phylogenetics.BestMatchGraphEditingCost

/-!
# Unsatisfiable relations and top-down editing of best match graphs

The explicit form of the unsatisfiable relations of a root partition, the edits forced by every
tree, the output, cost and consistency of top-down best match graph editing, and the running time
of the computation of the unsatisfiable relations on the unit-cost real RAM
`Cslib.Computability.RealExpRAM`, for the definitions of
`Domains.Biology.Phylogenetics.BestMatchGraphEditing` and the memory layout of
`Domains.Biology.Phylogenetics.BestMatchGraphEditingCost`.

## References

* [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Heuristic algorithms for best match graph
  editing*][schaller2021heuristic]
-/

public section

namespace Domains.Biology.Phylogenetics.BestMatchGraphEditing

universe u v

open Cslib.Computability
open WantedExt.Biology.AhoTreeCharacterizationWanted

/-- **Explicit unsatisfiable relations and consistent top-down editing.** Let $\alpha$ be a finite
set of vertices, $\sigma$ a colouring of $\alpha$ and $G$ a digraph on $\alpha$. A rooted
phylogenetic tree with leaf set $\alpha$ is represented by its family of clusters, a hierarchy on
$\alpha$, and trees below are such hierarchies. The best match graph of a tree has an arc from $x$
to $y$ exactly when $\sigma(x) \neq \sigma(y)$ and, for every vertex $y'$ of colour $\sigma(y)$, the
smallest cluster containing $x$ and $y$ lies inside the smallest cluster containing $x$ and $y'$. On
the vertex set $\alpha$, $U(G, \mathscr V)$ denotes the unsatisfiable relations of a partition
$\mathscr V$ of $\alpha$, and $U^*(G)$ the set of ordered pairs in the edit set of every tree. If
$G$ is properly coloured, that is, $\sigma(x) \neq \sigma(y)$ for every arc $(x, y)$ of $G$, then
the following hold.

1. For every partition $\mathscr V$ of $\alpha$ into at least two blocks, $U(G, \mathscr V)$ is the
   union of three pairwise disjoint sets: $U_1$, the arcs $(x, y)$ of $G$ such that the block of
   $\mathscr V$ containing $x$ does not contain $y$ but contains a vertex of colour $\sigma(y)$;
   $U_2$, the pairs $(x, y)$ that are not arcs of $G$ such that the block containing $x$ does not
   contain $y$ and contains no vertex of colour $\sigma(y)$; and $U_3$, the pairs $(x, y)$ of
   distinct vertices that are not arcs of $G$ such that $x$ and $y$ lie in a common block in which
   $y$ is the only vertex of colour $\sigma(y)$.
2. If $\alpha$ has at least two elements, $U^*(G)$ is the set of pairs $(x, y)$ of distinct
   vertices that are not arcs of $G$ such that $y$ is the only vertex of colour $\sigma(y)$.
3. Consider any run of top-down editing on $\alpha$ from $G$, with any choice of partitions,
   ending with the digraph $G'$, the tree with cluster set $H$ and the multiset $M$ of the edit
   sets of its steps. Then $H$ is a hierarchy on $\alpha$ whose best match graph is $G'$, $G'$ is
   a best match graph, the edit sets of different steps are pairwise disjoint, and the number of
   ordered pairs that are an arc of exactly one of $G$ and $G'$ is the sum of the sizes of the
   members of $M$, that is, the sum of the UR-costs of the partitions chosen along the run.

Moreover, if $G$ is a best match graph (the best match graph of some tree on $\alpha$), then every
run of top-down editing on $\alpha$ from $G$ that chooses each partition by the choice rules for
consistent top-down editing ends with $G$ itself. At each step, on the current vertex set and
digraph, these rules ask for a partition of least UR-cost among the partitions into at least two
blocks, or, when the Aho graph of the informative triples has at least two components and the
partition into their vertex sets has UR-cost $0$, for that partition.

Finally, the unsatisfiable relations can be computed in time quadratic in the number of vertices.
There are a program of the unit-cost real RAM and a natural number $C$ such that, for every $n$,
every digraph $G$ on the vertices $0, \dots, n - 1$, every colouring $\sigma$ of them by natural
numbers with $\sigma(x) \neq \sigma(y)$ for every arc $(x, y)$ of $G$, and every partition
$\mathscr V$ of the vertices into at least two blocks, the program, started at instruction $0$ on
the memory `Cost.input` of $G$, $\sigma$ and $\mathscr V$, halts within $C n^2$ steps, and its final
memory holds $U(G, \mathscr V)$, taken on the set of all vertices, as `Cost.Outputs` says. In the
memory `Cost.input`, word $0$ holds $n$, word $1 + v$ holds $\sigma(v)$, word $1 + n + v$ holds the
least vertex of the block of $\mathscr V$ that contains $v$, word $1 + 2n + nu + v$ holds $1$ if
$(u, v)$ is an arc of $G$ and $0$ otherwise, and every other word holds $0$; in the final memory,
word $1 + 2n + n^2 + nu + v$ holds $1$ if $(u, v) \in U(G, \mathscr V)$ and $0$ otherwise. The
unit-cost real RAM `Cslib.Computability.RealExpRAM` runs a finite list of instructions on memory
words holding real numbers (load a natural number, read and write through an address word, add,
subtract, multiply, divide, exponentiate, branch on a comparison, halt), one step per instruction.
The colours are natural numbers, the encoding of the source's colours.

Source: [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Heuristic algorithms for best match
graph editing* (§5: Lemma 1 for item 1; Theorem 2 for item 2; Algorithm 2, Lemma 2, Corollary 2
and Theorem 1 for item 3; Theorem 3 for the claim on best match graphs; Corollary 1 for the
running time)][schaller2021heuristic], which states the running time as quadratic in the number of
vertices and fixes no machine model. -/
public theorem_wanted unsatisfiableRelations_and_topDownRun_consistent :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (S : Type v) (σ : α → S) (G : Digraph α),
      ((∀ x y, G.Adj x y → σ x ≠ σ y) →
        (∀ P : Finpartition (Finset.univ : Finset α), 1 < P.parts.card →
          let U₁ : Set (α × α) := {p | G.Adj p.1 p.2 ∧
            ∃ B ∈ P.parts, p.1 ∈ B ∧ p.2 ∉ B ∧ ∃ z ∈ B, σ z = σ p.2}
          let U₂ : Set (α × α) := {p | ¬ G.Adj p.1 p.2 ∧
            ∃ B ∈ P.parts, p.1 ∈ B ∧ p.2 ∉ B ∧ ∀ z ∈ B, σ z ≠ σ p.2}
          let U₃ : Set (α × α) := {p | ¬ G.Adj p.1 p.2 ∧ p.1 ≠ p.2 ∧
            ∃ B ∈ P.parts, p.1 ∈ B ∧ p.2 ∈ B ∧ ∀ z ∈ B, σ z = σ p.2 → z = p.2}
          (unsatisfiableRelations G σ Finset.univ P.parts : Set (α × α)) = U₁ ∪ U₂ ∪ U₃ ∧
            Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₂ U₃) ∧
        (2 ≤ Fintype.card α →
          (forcedEdits G σ Finset.univ : Set (α × α)) =
            {p | ¬ G.Adj p.1 p.2 ∧ p.1 ≠ p.2 ∧ ∀ z, σ z = σ p.2 → z = p.2}) ∧
        (∀ (G' : Digraph α) (H : Finset (Finset α)) (M : Multiset (Finset (α × α))),
          TopDownRun σ (fun _ _ _ => True) Finset.univ G G' H M →
            Explains H G' σ ∧ IsBestMatchGraph G' σ ∧ M.Pairwise Disjoint ∧
              {p : α × α | ¬ (G.Adj p.1 p.2 ↔ G'.Adj p.1 p.2)}.ncard =
                (M.map Finset.card).sum)) ∧
      (IsBestMatchGraph G σ →
        ∀ (G' : Digraph α) (H : Finset (Finset α)) (M : Multiset (Finset (α × α))),
          TopDownRun σ (ConsistentChoice σ) Finset.univ G G' H M → G' = G)) ∧
    ∃ (code : List RealExpRAM.Instruction) (C : ℕ),
      ∀ (n : ℕ) (G : Digraph (Fin n)) (σ : Fin n → ℕ)
        (P : Finpartition (Finset.univ : Finset (Fin n))),
        (∀ x y, G.Adj x y → σ x ≠ σ y) → 1 < P.parts.card →
          ∃ mem, RealExpRAM.run code (C * n ^ 2) 0 (Cost.input G σ P) = some mem ∧
            Cost.Outputs G σ P mem

end Domains.Biology.Phylogenetics.BestMatchGraphEditing
