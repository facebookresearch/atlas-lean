/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FiveColorabilityP6FreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FiveColorabilityP6FreeFiveColorabilityP6FreeMemNP
import CSLibExt.Complexity.NPComplete.FiveColorabilityP6FreeHardness

/-!
# 5-COLORABILITY OF P6-FREE GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free

/-- **5-COLORABILITY OF P6-FREE GRAPHS is NP-complete.** The graph must have no induced path on
six vertices, and the color bound is five. The decision problem on bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY. S. Huang, "Improved
complexity results on k-coloring P_t-free graphs", European Journal of Combinatorics 51 (2016),
336-346, doi:10.1016/j.ejc.2015.06.005. -/
public theorem fiveColorabilityP6Free_npComplete :
    Cslib.Complexity.NPComplete fiveColorabilityP6FreeDec :=
  Cslib.Complexity.NPComplete.mk fiveColorabilityP6Free_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_fiveColorabilityP6Free)

end MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free
