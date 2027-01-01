/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeHardness
import CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# POLARITY OF (2K₂, C₅)-FREE GRAPHS is NP-complete

## Sources

- V. B. Le and R. Nevries, "Complexity and algorithms for recognizing polar and monopolar
  graphs", Theoretical Computer Science 528 (2014), 1-11, doi:10.1016/j.tcs.2014.01.032
  (recognizing polar graphs is NP-complete on {2K₂, C₅}-free co-planar graphs).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree

/-- **POLARITY OF (2K₂, C₅)-FREE GRAPHS is NP-complete.** The decision problem belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple
graph on $\{0, \dots, n - 1\}$ with no induced $2K_2$ and no induced $C_5$, given by a vertex
count $n$ and an edge list without repeated edges (in either orientation) or loops, decide
whether its vertex set can be split into a part inducing a complete multipartite graph and a
part inducing a disjoint union of cliques. -/
public theorem polarityTwoKTwoCFiveFree_npComplete :
    Cslib.Complexity.NPComplete polarityTwoKTwoCFiveFreeDec :=
  Cslib.Complexity.NPComplete.mk polarityTwoKTwoCFiveFree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_polarityTwoKTwoCFiveFree)

end MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree
