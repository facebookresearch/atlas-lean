/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STEINER TREE is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), STEINER TREE IN GRAPHS;
R. M. Karp, "Reducibility among combinatorial problems" (1972).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTree

/-!
# STEINER TREE is NP-complete

An undirected weighted graph, a list of terminals, and a budget `K`. The question is whether
some sublist of edges of total weight at most `K` connects all terminals. Weights are positive,
and there is at most one weighted edge per unordered vertex pair, so the edge list is a
weighted simple graph. A connecting edge set contains a tree of no greater weight, so
acyclicity need not be stated separately.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module holds no wanted statement; the wanted modules for STEINER TREE on restricted graph
classes import it for these definitions. The polynomial-time many-one reduction
`satDec_polyManyOneRed_steinerTree` from SAT (`Cslib.CookLevin.satDec`) is proved in
`CSLibExt.Complexity.NPComplete.SteinerTreeHardness`, and membership in `Cslib.Complexity.NP`,
`steinerTree_mem_NP`, in `CSLibExt.Complexity.NPComplete.SteinerTreeMemNP`.
-/

end MetaMathlibExt.Complexity.NPComplete.SteinerTree
