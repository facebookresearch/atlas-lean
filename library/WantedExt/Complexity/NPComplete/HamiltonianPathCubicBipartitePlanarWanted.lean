/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HAMILTONIAN PATH on cubic bipartite planar graphs is NP-complete

Source:
A. Munaro, "On line graphs of subcubic triangle-free graphs", Discrete Mathematics 340 (2017),
1210-1226, doi:10.1016/j.disc.2017.01.006, Theorem 23 ("Hamiltonian Path is NP-complete even for
planar cubic bipartite graphs");
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH (the parent problem).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import WantedExt.Complexity.NPComplete.HamiltonianPathUndirectedWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicBipartitePlanar

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph)

/-!
# HAMILTONIAN PATH on cubic bipartite planar graphs is NP-complete

INSTANCE: a finite simple undirected graph `G = (V, E)` that is bipartite, cubic (every vertex has
degree `3`) and planar (ISGCI class `gc_1334`, `bipartite ∩ cubic ∩ planar`).
QUESTION: does `G` contain a Hamiltonian path, i.e. a simple path through every vertex (endpoints
not specified)?

This is HAMILTONIAN PATH (Garey and Johnson [GT39]) restricted to planar cubic bipartite graphs;
Munaro (2017) proves it NP-complete there, by a reduction from HAMILTONIAN CYCLE THROUGH A SPECIFIED
EDGE on the same class. The instance type, the graph, the parent well-formedness condition and the
question are those of `HamiltonianPathUndirectedWanted` (`HamiltonianPathUndirectedInstance`: vertex
count and edge list on `Fin n`; `Graph`; `HamiltonianPathUndirected.WellFormed`: `0 < n` and a
simple edge list; `HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible`: a list of all
vertices without repetition whose consecutive entries are adjacent), reused unchanged; `WellFormed`
adds the class conditions. Bipartiteness is Mathlib's `SimpleGraph.IsBipartite` (2-colorable); cubic
is `SimpleGraph.IsRegularOfDegree 3`; planarity is `SimpleGraph.IsPlanar` from
`MathlibExt.Combinatorics.SimpleGraph.Planarity` (a crossing-free straight-line drawing, equivalent
to planarity for finite simple graphs by Fáry's theorem).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `hamiltonianPathCubicBipartitePlanarDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `hamiltonianPathCubicBipartitePlanarDec` from SAT (`Cslib.CookLevin.satDec`), which is already
proved NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT
turns the reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with
membership into NP-completeness.
-/

open Classical in
/-- Well-formedness of an instance: a well-formed HAMILTONIAN PATH instance (`0 < n`, a simple
graph given by an edge list) that is bipartite, cubic and planar. -/
def WellFormed (i : HamiltonianPathUndirectedInstance) : Prop :=
  HamiltonianPathUndirected.WellFormed i ∧ (Graph i).IsBipartite ∧ (Graph i).IsRegularOfDegree 3 ∧
    (Graph i).IsPlanar

open Classical in
/-- HAMILTONIAN PATH on cubic bipartite planar graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianPathCubicBipartitePlanarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianPathUndirectedInstance) x with
  | some i => decide (WellFormed i ∧
      HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible i)
  | none => false

/-- **HAMILTONIAN PATH on cubic bipartite planar graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted hamiltonianPathCubicBipartitePlanar_mem_NP :
    hamiltonianPathCubicBipartitePlanarDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to HAMILTONIAN PATH on cubic bipartite planar graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Munaro (2017), Theorem 23. -/
public theorem_wanted satDec_polyManyOneRed_hamiltonianPathCubicBipartitePlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianPathCubicBipartitePlanarDec

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicBipartitePlanar
