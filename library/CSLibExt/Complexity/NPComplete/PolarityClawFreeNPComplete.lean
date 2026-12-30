/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PolarityClawFree
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PolarityClawFreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# POLARITY OF CLAW-FREE GRAPHS is NP-complete

## Sources

- R. Churchley and J. Huang, "On the polarity and monopolarity of graphs", Journal of Graph
  Theory 76 (2014), 138-148, doi:10.1002/jgt.21755 (recognizing polarity is NP-complete for
  claw-free graphs).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PolarityClawFree

/-- **POLARITY OF CLAW-FREE GRAPHS is NP-complete.** The decision problem belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it. Given a claw-free
simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without
repeated edges (in either orientation) or loops, decide whether its vertex set can be split into
a part inducing a complete multipartite graph and a part inducing a disjoint union of cliques.
-/
public theorem polarityClawFree_npComplete : Cslib.Complexity.NPComplete polarityClawFreeDec :=
  Cslib.Complexity.NPComplete.mk polarityClawFree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_polarityClawFree)

end MetaMathlibExt.Complexity.NPComplete.PolarityClawFree
