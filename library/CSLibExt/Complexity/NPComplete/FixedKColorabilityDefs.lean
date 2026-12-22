/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs

/-!
# GRAPH K-COLORABILITY: definitions

The definitions that the theorems of `CSLibExt.Complexity.NPComplete.FixedKColorability` and
`CSLibExt.Complexity.NPComplete.FixedKColorabilityHardness` use.

Fix an integer `K ≥ 4`.
INSTANCE: a finite simple undirected graph `G = (V, E)`.
QUESTION: is `G` `K`-colorable, that is, is there a function `f : V → {1, 2, …, K}` such that
`f(u) ≠ f(v)` whenever `{u, v} ∈ E`? Equivalently (the ISGCI class "K-colorable"): can `V` be
partitioned into `K` independent sets?

Garey and Johnson [GT4] state GRAPH K-COLORABILITY with `K` in the instance (Karp 1972) and
comment: "Solvable in polynomial time for K = 2, but remains NP-complete for all fixed K ≥ 3 and,
for K = 3, for planar graphs having no vertex degree exceeding 4 [Garey, Johnson, and
Stockmeyer, 1976]." The case `K = 3` (3-COLORING) is proved NP-complete in
`CSLibExt.Computability.Complexity.Karp.ColorComplete`; this module defines the decision problem
for a fixed `K`. (A graph `G` is 3-colorable exactly when `G` plus `K - 3` new vertices adjacent to
everything, and to each other, is `K`-colorable, which carries hardness from `K = 3` to every
larger fixed `K`.) The ISGCI database lists recognition of the classes "4-colorable" (gc_1071),
"5-colorable" (gc_1182) and "6-colorable" (gc_1342) as NP-complete, citing Garey and Johnson.

`K` is fixed, not part of the input: the decision problem is `fixedKColorabilityDec k`, and
`fixedKColorability_mem_NP` and `col3Dec_polyManyOneRed_fixedKColorability` are stated for every
`k ≥ 4`. The instance, the graph and the question are those of `GraphColoringDefs` ([GT4]),
reused unchanged: vertex count, edge list on `Fin n` and number of colors, with
`GraphColoring.WellFormed` (a simple edge list), `GraphColoring.Graph` and
`GraphColoring.GraphColoringFeasible` (`(Graph i).Colorable i.2.2`, Mathlib's
`SimpleGraph.Colorable`). The restriction adds to well-formedness that the number of colors in the
instance is the fixed `k`, as in `TriangleFreeKColorabilityWanted`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC
NUMBER), comment "remains NP-complete for all fixed K ≥ 3";
M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems",
Theoretical Computer Science 1 (1976), 237-267, doi:10.1016/0304-3975(76)90059-1;
R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer
Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FixedKColorability

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- Well-formedness of an instance for the fixed number of colors `k`: a well-formed GRAPH
K-COLORABILITY instance whose number of colors is `k`. -/
def WellFormed (k : ℕ) (i : GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ i.2.2 = k

open Classical in
/-- GRAPH K-COLORABILITY, for the fixed number of colors `k`, as a decision problem over
bitstrings. -/
noncomputable def fixedKColorabilityDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoringInstance) x with
  | some i => decide (WellFormed k i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.FixedKColorability
