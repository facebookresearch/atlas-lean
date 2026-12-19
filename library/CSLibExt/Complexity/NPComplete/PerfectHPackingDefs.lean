/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsDefs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

/-!
# PERFECT H-PACKING: definitions

The definitions that the statements of `WantedExt.Complexity.NPComplete.PerfectHPackingWanted` use,
moved here so that their proofs can import them.

For a fixed graph `H`: INSTANCE: a graph `G = (V, E)` with `|V|` divisible by `|V(H)|`.
QUESTION: can `V` be partitioned into blocks, each inducing a subgraph of `G` that contains a
spanning copy of `H`? Kirkpatrick and Hell prove this NP-complete whenever `H` has a connected
component with at least 3 vertices (when every component of `H` has at most 2 vertices, the
problem is solvable in polynomial time via matching).

`H` is not part of the instance: it is the pattern `(m, hs)` (vertices `Fin m`, simple edge list
`hs`), a parameter of the decision problem `perfectHPackingDec m hs`, and the statements of
`PerfectHPackingWanted` are stated for every pattern satisfying `ValidPattern`. The question and the
well-formedness condition are those of
`CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsDefs` (the `H`-factor form, where
each block's induced subgraph has a spanning subgraph isomorphic to `H`), applied to the instance
with that fixed pattern (`withPattern`); its well-formedness asks `|V| = q|V(H)|` for a positive
integer `q`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
D. G. Kirkpatrick and P. Hell, "On the completeness of a generalized matching
problem", Proceedings of the 10th Annual ACM Symposium on Theory of Computing
(1978), 240-245, doi:10.1145/800133.804353;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), comment to problem [GT12]
PARTITION INTO ISOMORPHIC SUBGRAPHS.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PerfectHPacking

/-- An instance: vertex count `n` of `G` (vertices `Fin n`) and the edge list of `G`. -/
abbrev PerfectHPackingInstance := ℕ × List (ℕ × ℕ)

/-- The PARTITION INTO ISOMORPHIC SUBGRAPHS instance with graph `G = i` and pattern
`H = (m, hs)`. -/
def withPattern (m : ℕ) (hs : List (ℕ × ℕ)) (i : PerfectHPackingInstance) :
    PartitionIntoIsomorphicSubgraphs.PartitionIntoIsomorphicSubgraphsInstance :=
  (i.1, i.2, m, hs)

/-- **Valid packing patterns.** A pattern $H = (m, hs)$ is valid when $hs$ is a simple edge list on
$m$ vertices (no duplicate edges in either orientation, no self-loops, and endpoints in range) and
$H$ has a connected component with at least $3$ vertices, the case of Kirkpatrick and Hell (1978).
-/
def ValidPattern (m : ℕ) (hs : List (ℕ × ℕ)) : Prop :=
  (hs.Nodup ∧ ∀ e ∈ hs, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ hs) ∧
    ∃ c : (Cslib.Complexity.Karp.edgeGraph m hs).ConnectedComponent, 3 ≤ c.supp.ncard

open Classical in
/-- PERFECT H-PACKING for the fixed pattern `H = (m, hs)` as a decision problem over
bitstrings. -/
noncomputable def perfectHPackingDec (m : ℕ) (hs : List (ℕ × ℕ)) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := PerfectHPackingInstance) x with
  | some i => decide (PartitionIntoIsomorphicSubgraphs.WellFormed (withPattern m hs i) ∧
      PartitionIntoIsomorphicSubgraphs.PartitionIntoIsomorphicSubgraphsFeasible
        (withPattern m hs i))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PerfectHPacking
