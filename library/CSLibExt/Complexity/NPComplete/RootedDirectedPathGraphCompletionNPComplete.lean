/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionDefs
import CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionHardness
import CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# ROOTED DIRECTED PATH GRAPH COMPLETION is NP-complete

This module proves `rootedDirectedPathGraphCompletion_npComplete`: ROOTED DIRECTED PATH GRAPH
COMPLETION is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion

set_option linter.style.longLine false in
/-- **ROOTED DIRECTED PATH GRAPH COMPLETION is NP-complete.** The decision problem ROOTED DIRECTED
PATH GRAPH COMPLETION belongs to NP, and every decision problem $L$ in NP has a polynomial-time
many-one reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/graph-covering-and-domination/graph-completion-problems/rooted-directed-path-graph-completion-np.md`,
which credits [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness* (problem [GT36] PATH GRAPH COMPLETION, p. 199, the comment on the variant for
intersection graphs of directed paths in an oriented rooted tree, attributed there to F. Gavril,
1977b)][garey1979computers] (not read; unverified). -/
public theorem rootedDirectedPathGraphCompletion_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
      rootedDirectedPathGraphCompletionDec :=
  ⟨rootedDirectedPathGraphCompletion_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_rootedDirectedPathGraphCompletion⟩

end MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion
