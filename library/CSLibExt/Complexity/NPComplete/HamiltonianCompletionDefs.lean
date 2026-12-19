/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Set.Card

/-!
# HAMILTONIAN COMPLETION: definitions

These are the definitions that the `theorem_wanted` statement of
`WantedExt.Complexity.NPComplete.HamiltonianCompletionWanted` uses, moved here from that module so
that its proof can import them from `CSLibExt`.

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |V|`. QUESTION: is there a superset
`E'` containing `E` such that `|E' - E| ≤ K` and the graph `G' = (V, E')` has a Hamiltonian
circuit?

The superset `E'` is a simple graph `H ≥ G` on the same vertices, `|E' - E|` is
`(H.edgeSet \ G.edgeSet).ncard`, and a Hamiltonian circuit is a closed walk `p` with
`p.IsHamiltonianCycle` (a cycle through every vertex exactly once). Mathlib's
`SimpleGraph.IsHamiltonian` holds vacuously on one vertex, so the existence of a Hamiltonian
cycle is stated directly; it fails on fewer than three vertices.

The vertex set is given explicitly as the list `[0, 1, ..., n - 1]`, as in Garey and Johnson's
standard graph encoding (a vertex list and an edge list), so an instance's encoding has length at
least `|V|`. With `n` given only in binary, an edgeless graph with `K = |V|` would be a
yes-instance of `O(log |V|)` bits whose natural certificate (the added edges) is exponentially
longer, a succinct variant that the cited results do not cover.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT34] HAMILTONIAN COMPLETION;
R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer
Computations* (R. E. Miller and J. W. Thatcher, eds.), Plenum Press (1972), 85-103,
doi:10.1007/978-1-4684-2001-2_9 (HAMILTONIAN CIRCUIT);
D. Gamarnik and M. Sviridenko, "Hamiltonian completions of sparse random graphs", Discrete
Applied Mathematics 152 (2005), 139-158, doi:10.1016/j.dam.2005.05.001.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCompletion

/-- An instance: vertex list (well-formed when it is `[0, 1, ..., n - 1]`; vertices `Fin n`),
edge list, bound `K`. -/
abbrev HamiltonianCompletionInstance := List ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : HamiltonianCompletionInstance) : SimpleGraph (Fin i.1.length) :=
  Cslib.Complexity.Karp.edgeGraph i.1.length i.2.1

/-- Well-formedness of an instance: the vertex list is `[0, 1, ..., n - 1]` with `n` its length,
the edge list describes a simple graph on `Fin n` (no duplicate edges in either orientation, no
self-loops, endpoints in range), and `0 < K ≤ |V| = n`. -/
def WellFormed (i : HamiltonianCompletionInstance) : Prop :=
  i.1 = List.range i.1.length ∧
    (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1.length

/-- Some simple graph `H ≥ G` on the same vertices has at most `K` edges outside `G` and a
Hamiltonian cycle. -/
def HamiltonianCompletionFeasible (i : HamiltonianCompletionInstance) : Prop :=
  ∃ H : SimpleGraph (Fin i.1.length), Graph i ≤ H ∧
    (H.edgeSet \ (Graph i).edgeSet).ncard ≤ i.2.2 ∧
    ∃ v, ∃ p : H.Walk v v, p.IsHamiltonianCycle

open Classical in
/-- HAMILTONIAN COMPLETION as a decision problem over bitstrings. -/
noncomputable def hamiltonianCompletionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianCompletionInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCompletionFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCompletion
