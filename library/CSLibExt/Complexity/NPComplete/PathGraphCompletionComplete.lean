/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathGraphCompletionDefs
import CSLibExt.Complexity.NPComplete.PathGraphCompletionHardness
import CSLibExt.Complexity.NPComplete.PathGraphCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # PATH GRAPH COMPLETION is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.PathGraphCompletion

/-- **PATH GRAPH COMPLETION is NP-complete.** The decision problem over bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT36] PATH GRAPH COMPLETION, p. 199 (reference:
[Gavril, 1977b], listed in Garey and Johnson's bibliography as F. Gavril, private communication;
transformation from INTERVAL GRAPH COMPLETION). -/
public theorem pathGraphCompletion_npComplete :
    Cslib.Complexity.NPComplete pathGraphCompletionDec :=
  Cslib.Complexity.NPComplete.mk pathGraphCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_pathGraphCompletion)

end MetaMathlibExt.Complexity.NPComplete.PathGraphCompletion
