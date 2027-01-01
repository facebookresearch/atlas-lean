/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STEINER TREE IN GRAPHS (unit weights) for K₃,₃-free graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND12] STEINER TREE IN GRAPHS, comment:
remains NP-complete if all edge weights are equal, even if ... `G` is planar;
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985),
434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (row "K3,3-free", column STEINER TREE);
C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the
21st century", Discrete Applied Mathematics 323 (2022), 184-200,
doi:10.1016/j.dam.2021.05.021, Table 1 (row K3,3-FREE*, column ST TREE: "N [GJ]").
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.SteinerTreeK33FreeHardness

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeK33Free

/-!
# STEINER TREE IN GRAPHS (unit weights) for K₃,₃-free graphs is NP-complete

INSTANCE: a graph `G = (V, E)` with no subgraph homeomorphic to `K₃,₃`, a subset `R ⊆ V`, and a
positive integer `K`. QUESTION: is there a subtree of `G` that includes all the vertices of `R`
and has at most `K` edges?

This is STEINER TREE IN GRAPHS (`CSLibExt.Complexity.NPComplete.SteinerTreeDefs`, [ND12]) with
unit edge weights, restricted to the class that Johnson's 1985 table calls "K3,3-free" and de
Figueiredo et al. call K3,3-FREE*: "the class of graphs that contain no subgraphs homeomorphic to
K3,3; in other words, the class of graphs that do not contain K3,3 as a topological minor". The
predicate is `DominatingSetK33Free.HasK33Subdivision` (a subgraph homeomorphic to `K₃,₃`, i.e. a
subdivision of `K₃,₃`: six distinct branch vertices joined by nine paths that meet only at common
endpoints). The instance, the parent well-formedness condition (simple weighted edge list, positive
weights, distinct terminals in range) and the question (a sublist of edges of total weight at most
`K` connecting all terminals, which with unit weights is a subtree with at most `K` edges) are that
module's; unit weights, at least one vertex (a tree is nonempty, so the empty graph has no subtree),
`K > 0` and the restriction are added to `WellFormed`, as in `SteinerTreeBipartiteWanted`. Every
planar graph is K3,3-free (Kuratowski), so the class contains the planar graphs on which [ND12]
records the unit-weight problem NP-complete; de Figueiredo et al. derive the K3,3-free entries from
the planar ones in this way.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states membership in `Cslib.Complexity.NP`. The polynomial-time many-one reduction from
SAT, `satDec_polyManyOneRed_steinerTreeK33Free`, is proved in
`CSLibExt.Complexity.NPComplete.SteinerTreeK33FreeHardness`.
-/

/-- **STEINER TREE IN GRAPHS (unit weights) for K₃,₃-free graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted steinerTreeK33Free_mem_NP :
    steinerTreeK33FreeDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeK33Free
