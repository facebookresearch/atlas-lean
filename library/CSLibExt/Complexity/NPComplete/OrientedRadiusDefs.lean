/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.OrientedDiameterDefs

/-!
# ORIENTED RADIUS: definitions

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |V|`. QUESTION: can the edges of `G`
be oriented so that the resulting directed graph is strongly connected and has radius no more
than `K`?

This is ORIENTED DIAMETER ([GT64]) with "diameter" replaced by "radius". The instance type,
`OrientedDiameter.Graph`, `OrientedDiameter.WellFormed` (a simple edge list on `Fin n` and
`0 < K ≤ |V|`) and `OrientedDiameter.ReachWithin` (reachability along at most `K` arcs) are
reused unchanged, and an orientation is again a Mathlib `Digraph` `D` with
`(Graph i).IsOrientation D.Adj`.

Radius follows Chvátal and Thomassen: the radius of a strongly connected digraph is
`min_u max_v max {dist(u, v), dist(v, u)}`. The radius is at most `K` exactly when some centre
`c` reaches every vertex `v`, and is reached from every vertex `v`, along at most `K` arcs. The
definitions state only this condition, which implies strong connectivity, the question's first
condition.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

The membership `orientedRadius_mem_NP` and the reduction `satDec_polyManyOneRed_orientedRadius`,
the two halves of NP-completeness, are stated with these definitions.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT64] ORIENTED DIAMETER, p. 205
(comment: "The variation in which 'diameter' is replaced by 'radius' is also NP-complete.");
V. Chvátal and C. Thomassen, "Distances in orientations of graphs", Journal of
Combinatorial Theory, Series B 24 (1978), 61-75,
doi:10.1016/0095-8956(78)90078-3 (also Stanford report STAN-CS-75-517, 1975: deciding whether
a graph admits an orientation of radius two is NP-hard).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientedRadius

/-- Some orientation of the graph has radius at most `K`: some centre `c` reaches every vertex,
and is reached from every vertex, along at most `K` arcs (hence the orientation is strongly
connected). -/
def OrientedRadiusFeasible (i : OrientedDiameter.OrientedDiameterInstance) : Prop :=
  ∃ D : Digraph (Fin i.1), (OrientedDiameter.Graph i).IsOrientation D.Adj ∧
    ∃ c, ∀ v, OrientedDiameter.ReachWithin D i.2.2 c v ∧ OrientedDiameter.ReachWithin D i.2.2 v c

open Classical in
/-- ORIENTED RADIUS as a decision problem over bitstrings. -/
noncomputable def orientedRadiusDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := OrientedDiameter.OrientedDiameterInstance) x with
  | some i => decide (OrientedDiameter.WellFormed i ∧ OrientedRadiusFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.OrientedRadius
