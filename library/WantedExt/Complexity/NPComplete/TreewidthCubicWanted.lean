/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TREEWIDTH OF CUBIC GRAPHS is NP-complete

Source:
H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S. Pandey
and O. Suchý, "Treewidth is NP-complete on cubic graphs", Electronic Journal of Combinatorics
32(3) (2025), #P3.36, doi:10.37236/13205 (arXiv:2301.10031, "Treewidth is NP-complete on cubic
graphs (and related results)", Theorem 4.1: "Treewidth is NP-complete on regular graphs of
degree 3").
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.TreewidthCubicDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.TreewidthWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCubic

open MetaMathlibExt.Complexity.NPComplete.Treewidth

/-!
# TREEWIDTH OF CUBIC GRAPHS is NP-complete

INSTANCE: a cubic graph `G = (V, E)` (every vertex has degree exactly 3) and an integer `K`.
QUESTION: is the treewidth of `G` at most `K`?

This is TREEWIDTH (`WantedExt.Complexity.NPComplete.TreewidthWanted`) restricted to cubic
graphs: the instance type, graph, well-formedness and question are those of that module, and
the restriction `SimpleGraph.IsRegularOfDegree 3` (Mathlib) is added to well-formedness.
Bodlaender et al. define "a graph `G` is `d`-regular if each vertex has degree `d`" and "`G` is
cubic if `G` is 3-regular", and prove NP-completeness in their Theorem 4.1.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Membership in `Cslib.Complexity.NP`, `treewidthCubic_mem_NP`, is proved in
`CSLibExt.Complexity.NPComplete.TreewidthCubicMemNP`; the well-formedness predicate and the
decision problem are in `CSLibExt.Complexity.NPComplete.TreewidthCubicDefs`. The remaining
statement asks for a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to TREEWIDTH OF CUBIC GRAPHS.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Bodlaender et al. (2025), Theorem 4.1. -/
public theorem_wanted satDec_polyManyOneRed_treewidthCubic :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthCubicDec

end MetaMathlibExt.Complexity.NPComplete.TreewidthCubic
