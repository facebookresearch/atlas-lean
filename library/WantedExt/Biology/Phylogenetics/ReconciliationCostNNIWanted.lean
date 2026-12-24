/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.ReconciliationCostNNICost

/-! # Evaluating nearest-neighbour interchanges on a pointer machine

A target statement: a single pointer-machine program computes the optimal costs from the cost
matrices after $N$ candidate nearest-neighbour interchanges of a gene tree $G$ within a number of
steps of order $|S'|\,|G| + |S'|\,(h(G) + 1)\,N$. The machine, the input records and the output
fields are those of `Domains.Biology.Phylogenetics.ReconciliationCostNNI.Cost`: extended real
scalars with the literals $0$, $1$ and $\infty$, addition and the minimum as primitive operations,
the comparisons `≤` and `=` as primitive predicates, and one step for every executed instruction.

## References

* T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
  *Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
  Molecular Biology 8 (2013), article 12.
-/

public section

namespace Domains.Biology.Phylogenetics.ReconciliationCostNNI.Cost

open Cslib.Computability.Machines

/-- **Running time of interchange evaluations.** Consider the pointer machine whose records and
registers hold pointers and extended real numbers, in which every executed instruction costs one
step: reading or writing a field, copying a register, allocating a record, testing a pointer,
applying the literal $0$, $1$ or $\infty$, an addition or a minimum to scalar registers, comparing
two scalars by $\le$ or $=$, jumping and halting. There are a program $P$ for this machine, with
some fixed number $k$ of working fields and registers, and a constant $C$ such that the following
holds for every dated species tree $S'$ on a finite set $X$ of vertices, each with at most two
children, every enumeration of $X$ by non-decreasing dates, all event costs
$\delta, \tau, \lambda \ge 0$, every gene tree $G$ whose $m$ nodes have distinct names, of height
$h(G)$, and every list of $N$ candidate interchanges $(v_j, e_j)$. Started on the records of these
data, $P$ halts within $C\,|X|\,(m + (h(G) + 1)\,N)$ steps, with the optimal cost $C(G'_j, S')$ from
the cost matrix of Definition 3 of the source in the output field of the record of candidate $j$,
where $G'_j$ is obtained from $G$ by the nearest-neighbour interchange on the edge above the node
named $v_j$ in the direction $e_j$ ($G'_j = G$ when that node is a leaf or the root, or when no node
is named $v_j$). The record of a species vertex holds its date and pointers to its children and to
the next vertex of the order; the record of a gene node holds pointers to its children or to its
species vertex; the record of a candidate holds a pointer to the node named $v_j$, its direction and
a pointer to the next candidate; the three costs are in registers.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Theorem 2, with Algorithm 1), stated there as the bound
$O(|S|^2\,|G| + |S|^2\,h(G)\,N)$ for the $N$ interchanges examined by the authors' hill-climbing
procedure on the subdivision $S'$ of a species tree $S$, with $|S'| = O(|S|^2)$. -/
theorem_wanted nniEvaluations_unit_cost :
    ∃ (k : ℕ) (P : List (PointerMachine.Instr (signature k))) (C : ℕ),
      ∀ (X : Type) [Fintype X] (S : DatedSpeciesTree X) (κ : EventCosts) (V : Type)
        [DecidableEq V] (G : GeneTree V X) (cands : List (V × Bool))
        (e : X ≃ Fin (Fintype.card X)),
        (∀ x, (S.children x).length ≤ 2) → IsDateOrder S e → G.names.Nodup →
        ∃ c, PointerMachine.run P
            (C * (Fintype.card X * (G.names.length + (height G + 1) * cands.length)))
            (input k S κ G cands e) = some c ∧ c.halted = true ∧ Outputs S κ G cands c

end Domains.Biology.Phylogenetics.ReconciliationCostNNI.Cost
