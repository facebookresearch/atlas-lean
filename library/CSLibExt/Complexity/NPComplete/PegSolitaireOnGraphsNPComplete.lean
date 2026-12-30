/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PegSolitaireOnGraphsDefs
import CSLibExt.Complexity.NPComplete.PegSolitaireOnGraphsHardness
import CSLibExt.Complexity.NPComplete.PegSolitaireOnGraphsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SOLVABILITY OF PEG SOLITAIRE ON GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs

/-- **SOLVABILITY OF PEG SOLITAIRE ON GRAPHS is NP-complete.** The decision problem on bitstrings,
which asks whether a graph is solvable from some initial hole, belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: K. Ito and Y. Takenaga, "Solvability of peg solitaire on graphs is NP-complete", IEICE
Transactions on Information and Systems E106-D (2023), 1111-1116, doi:10.1587/transinf.2022EDP7092.
-/
public theorem pegSolitaireOnGraphs_npComplete :
    Cslib.Complexity.NPComplete pegSolitaireOnGraphsDec :=
  Cslib.Complexity.NPComplete.mk pegSolitaireOnGraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_pegSolitaireOnGraphs)

end MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs
