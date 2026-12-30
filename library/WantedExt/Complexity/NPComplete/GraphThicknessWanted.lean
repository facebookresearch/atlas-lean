/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH THICKNESS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), open problem [OPEN3] GRAPH
GENUS (comment: "Does `G` have thickness `K` or less" is listed as an open
generalization of planarity);
A. Mansfield, "Determining the thickness of graphs is NP-hard", Mathematical
Proceedings of the Cambridge Philosophical Society 93 (1983), 9-23,
doi:10.1017/S030500410006028X.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphThicknessDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphThickness

/-!
# GRAPH THICKNESS is NP-complete

INSTANCE: a graph `G = (V, E)` and a positive integer `K`. QUESTION: does `G` have thickness
`K` or less, i.e., can `E` be partitioned into `K` disjoint sets `E₁, E₂, …, E_K` such that
each subgraph `Gᵢ = (V, Eᵢ)` is planar?

The partition is a map `f` from the edges (positions in the edge list) to `Fin K`, with
`Eᵢ = f⁻¹(i)`; under `WellFormed` the edge list has no duplicate edges in either orientation,
so positions are edges. `Gᵢ = (V, Eᵢ)` is the spanning subgraph `edgeGraph n Eᵢ` on all `n`
vertices. Planarity is the shared MathlibExt predicate `SimpleGraph.IsPlanar` (a crossing-free
straight-line drawing); by Fáry's theorem this is planarity for finite simple graphs. Each
`Gᵢ` has its own drawing.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `graphThicknessDec` in `Cslib.Complexity.NP`, and a
polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to `graphThicknessDec` from
SAT (`Cslib.CookLevin.satDec`), which is already proved NP-complete.
`Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into NP-completeness.
-/

open Classical in
/-- GRAPH THICKNESS as a decision problem over bitstrings. -/
noncomputable def graphThicknessDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphThicknessInstance) x with
  | some i => decide (WellFormed i ∧ GraphThicknessFeasible i)
  | none => false

/-- **GRAPH THICKNESS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted graphThickness_mem_NP :
    graphThicknessDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GRAPH THICKNESS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Mansfield (1983); Garey and Johnson (1979) list the
problem as open problem [OPEN3]. -/
public theorem_wanted satDec_polyManyOneRed_graphThickness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphThicknessDec

end MetaMathlibExt.Complexity.NPComplete.GraphThickness
