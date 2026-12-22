/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH K-COLORABILITY on (K_4, claw, diamond)-free graphs is NP-complete

Source:
D. Král', J. Kratochvíl, Z. Tuza, and G. J. Woeginger, "Complexity of coloring graphs without
forbidden induced subgraphs", Graph-Theoretic Concepts in Computer Science (WG 2001), LNCS
2204, 254-262, doi:10.1007/3-540-45477-2_23 (3-colorability is NP-complete for
(K₄, K₁,₃, diamond)-free graphs);
P. A. Golovach, M. Johnson, D. Paulusma, and J. Song, "A survey on the computational complexity
of coloring graphs with forbidden subgraphs", Journal of Graph Theory 84 (2017), 331-363,
doi:10.1002/jgt.22028, proof of Theorem 21(i).2 (records that result);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree

/-!
# GRAPH K-COLORABILITY on (K_4, claw, diamond)-free graphs is NP-complete

INSTANCE: a finite simple undirected graph `G = (V, E)` with no induced subgraph isomorphic to
`K_4`, to the claw `K_{1,3}`, or to the diamond (`K_4` minus an edge), and a positive integer
`K`.
QUESTION: is `G` properly `K`-colorable, i.e. is there a map `c : V → {1, …, K}` with
`c(u) ≠ c(v)` for every edge `uv`?

This is GRAPH K-COLORABILITY (`GraphColoringWanted`, Garey and Johnson [GT4]) restricted to the
class of `(K_4, claw, diamond)`-free graphs (ISGCI class `gc_919`). Král', Kratochvíl, Tuza and
Woeginger prove 3-colorability NP-complete on this class, as recorded by Golovach, Johnson,
Paulusma and Song ("3-Colouring is NP-complete ... for (K₄, K₁,₃, co-(2P₁ + P₂))-free graphs";
the complement of `2P₁ + P₂` is the diamond). The instance type, the graph, the parent
well-formedness condition and the question are those of `GraphColoringWanted`
(`GraphColoring.GraphColoringInstance`: vertex count, edge list on `Fin n`, number of colors;
`GraphColoring.Graph`, `GraphColoring.WellFormed`, `GraphColoring.GraphColoringFeasible`, i.e.
`(Graph i).Colorable K`); `WellFormed` adds `0 < K` and the class conditions. `K_4`-free is
Mathlib's `SimpleGraph.CliqueFree 4` (a copy of `K_4` is always induced); the claw is
`completeBipartiteGraph (Fin 1) (Fin 3)` and the diamond is `K_4` on `Fin 4` with the edge
`{0, 1}` deleted; induced subgraphs are Mathlib's `SimpleGraph.IsIndContained` (an embedding
preserving adjacency and non-adjacency), as in `ChromaticNumberHFreeGraphsWanted`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- The diamond: `K_4` on `Fin 4` minus the edge `{0, 1}`. -/
abbrev diamond : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

/-- Well-formedness of an instance: a well-formed GRAPH K-COLORABILITY instance (a simple graph
given by an edge list), `K` is positive, the graph has no `K_4`, and neither the claw
`K_{1,3}` nor the diamond is an induced subgraph of it. -/
def WellFormed (i : GraphColoring.GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ (GraphColoring.Graph i).CliqueFree 4 ∧
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained (GraphColoring.Graph i) ∧
    ¬ diamond.IsIndContained (GraphColoring.Graph i)

open Classical in
/-- GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free graphs as a decision problem over
bitstrings. -/
noncomputable def coloringK4ClawDiamondFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoring.GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

/-- **GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted coloringK4ClawDiamondFree_mem_NP :
    coloringK4ClawDiamondFreeDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free graphs.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: generalising Král', Kratochvíl, Tuza and Woeginger (2001),
who prove it for $K = 3$ colours (3-COLORABILITY is NP-complete for ($K_4$, claw, diamond)-free
graphs), as recorded in Golovach, Johnson, Paulusma and Song (2017), proof of Theorem 21(i).2. -/
public theorem_wanted satDec_polyManyOneRed_coloringK4ClawDiamondFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec coloringK4ClawDiamondFreeDec

end MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree
