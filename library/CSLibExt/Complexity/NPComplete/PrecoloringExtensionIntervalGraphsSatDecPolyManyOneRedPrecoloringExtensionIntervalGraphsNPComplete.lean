/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphsSatDecPolyManyOneRedPrecoloringExtensionIntervalGraphs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PRECOLORING EXTENSION ON INTERVAL GRAPHS is NP-complete

## Sources

- M. Biró, M. Hujter, and Zs. Tuza, "Precoloring extension. I. Interval graphs", Discrete
  Mathematics 100(1-3) (1992), 267-279, doi:10.1016/0012-365X(92)90646-W.
- D. Marx, *Graph Coloring with Local and Global Constraints*, Ph.D. thesis, Budapest University
  of Technology and Economics (2004), Chapter 3 (records the result of Biró, Hujter, and Tuza).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphs

/-- **PRECOLORING EXTENSION ON INTERVAL GRAPHS is NP-complete.** The palette size and a proper
partial coloring are part of the input. The decision problem belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it. -/
public theorem precoloringExtensionIntervalGraphs_npComplete :
    Cslib.Complexity.NPComplete precoloringExtensionIntervalGraphsDec :=
  Cslib.Complexity.NPComplete.mk precoloringExtensionIntervalGraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_precoloringExtensionIntervalGraphs)

end MetaMathlibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphs
