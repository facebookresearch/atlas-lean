/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.ThreeDimensionalImbalanceCost

/-! # Linear-time node statistics of rooted 3D trees on a pointer machine

A target statement: a single pointer-machine program computes the four node statistics of every
vertex other than the root of a rooted 3D tree within a number of steps linear in the
number of vertices. The machine, the input records and the output fields are those of
`Domains.Biology.Phylogenetics.ThreeDimensionalImbalance.Cost`: real scalars with the
natural-number literals, the four field operations, the square root and the arccosine as
primitive operations, the comparisons `≤` and `=` as primitive predicates, and one step for every
executed instruction.

## References

- [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models using
  graph-theoretical approaches*][kersting2023measuring]
-/

public section

namespace Domains.Biology.Phylogenetics.ThreeDimensionalImbalance.Cost

open Cslib.Computability.Machines

/-- **Linear time for the node statistics.** Consider the pointer machine whose records and
registers hold pointers and real numbers, in which every executed instruction costs one step:
reading or writing a field, copying a register, allocating a record, testing a pointer, applying
a natural-number literal, an addition, a subtraction, a multiplication, a division, a square root
or an arccosine to real registers, comparing two reals by $\le$ or $=$, jumping and halting.
There are a program $P$ for this machine, with some fixed number $k$ of working fields and
registers, and a constant $C$ such that, for every rooted 3D tree $\mathsf{T}$ whose vertices lie
at pairwise distinct points and whose edges have positive weights, with $m + n$ vertices
($n$ leaves and $m$ interior vertices), and every enumeration $e$ of its vertices that lists every
vertex after all its descendants, $P$ started on the records of $\mathsf{T}$ and $e$ halts within
$C\,(m + n)$ steps with the four node statistics $\mathcal{A}(v)$, $\alpha(v)$, $\mu(v)$ and
$\mathcal{M}(v)$ of every vertex $v \ne \rho$ in the output fields of the record of $v$. The
record of a vertex holds its coordinates, the weight of its incoming edge, a pointer to the record
of its parent and a pointer to the next record of the enumeration.

Source: [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models
using graph-theoretical approaches* (Proposition 4.10, p. 16; proof in Appendix B.2,
p. 34)][kersting2023measuring], for the rooted 3D trees of §2.2 (p. 4); its proof assumes a data
structure giving the parent and the children of a vertex in constant time, and a vertex order
listing each vertex after every vertex below it, and the records give the parents and such an
order. -/
theorem_wanted nodeStatistics_unit_cost :
    ∃ (k : ℕ) (P : List (PointerMachine.Instr (signature k))) (C : ℕ),
      ∀ (V : Type) [Fintype V] [DecidableEq V] (T : RootedTree3D V)
        (e : V ≃ Fin (Fintype.card V)), T.HasPositiveEdges → Function.Injective T.pos →
        IsDescendantsFirst T e →
        ∃ c, PointerMachine.run P (C * Fintype.card V) (input k T e) = some c ∧
          c.halted = true ∧ Outputs T e c

end Domains.Biology.Phylogenetics.ThreeDimensionalImbalance.Cost
