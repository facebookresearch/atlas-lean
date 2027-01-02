/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeightsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeightsHardness
import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeightsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# MULTIPLE CHOICE BRANCHING ON STRONGLY CONNECTED DIGRAPHS WITH EQUAL WEIGHTS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights

/-- **MULTIPLE CHOICE BRANCHING ON STRONGLY CONNECTED DIGRAPHS WITH EQUAL WEIGHTS is NP-complete.**
This decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance is a strongly connected digraph on the
vertices `0, …, n - 1`, given by `n` and a list of arcs without loops or repeated arcs, all of the
same positive weight and each with a class, and a positive integer `K`, and the question is whether
some set of arcs of total weight at least `K` contains no directed cycle, no two arcs entering the
same vertex and no two arcs of the same class; bitstrings that encode no such instance are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND11] MULTIPLE CHOICE BRANCHING, p. 208, comment
(the entry's reference is [Garey and Johnson, ——], unpublished; transformation from 3SAT). -/
public theorem multipleChoiceBranchingStronglyConnectedEqualWeights_npComplete :
    Cslib.Complexity.NPComplete multipleChoiceBranchingStronglyConnectedEqualWeightsDec :=
  Cslib.Complexity.NPComplete.mk multipleChoiceBranchingStronglyConnectedEqualWeights_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_multipleChoiceBranchingStronglyConnectedEqualWeights)

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights
