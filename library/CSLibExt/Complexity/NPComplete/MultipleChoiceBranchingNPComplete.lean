/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingMemNP
import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingSatDecPolyManyOneRedMultipleChoiceBranching
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MULTIPLE CHOICE BRANCHING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching

/-- **MULTIPLE CHOICE BRANCHING is NP-complete.** The decision problem MULTIPLE CHOICE BRANCHING
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Given a directed graph on $\{0, \dots, n - 1\}$ without loops or repeated arcs, with positive arc
weights, a partition of its arcs into classes and a positive integer $K$, decide whether some set
of arcs of total weight at least $K$ is a branching (no directed cycle and no two arcs entering the
same vertex) containing at most one arc from each class.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND11] MULTIPLE CHOICE BRANCHING (credited there to
Garey and Johnson, unpublished; transformation from 3SAT). -/
public theorem multipleChoiceBranching_npComplete :
    Cslib.Complexity.NPComplete multipleChoiceBranchingDec :=
  Cslib.Complexity.NPComplete.mk multipleChoiceBranching_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipleChoiceBranching)

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching
