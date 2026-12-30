/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HornCoreDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.HornCoreHardness
import CSLibExt.Complexity.NPComplete.HornCoreMemNP

/-!
# HORN CORE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.HornCore

/-- **HORN CORE is NP-complete.** Given a set of distinct assignments and a positive threshold,
deciding whether a subset of at least that size is the model set of a Horn formula belongs to
NP. Every decision problem in NP has a polynomial-time many-one reduction to it.

Source: P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem
MAXIMUM HORN CORE (decision version). D. Kavvadias, C. H. Papadimitriou and M. Sideri, "On Horn
envelopes and hypergraph transversals", Algorithms and Computation (ISAAC 1993), Lecture Notes
in Comput. Sci. 762, Springer (1993), 399-405, doi:10.1007/3-540-57568-5_271. G. Gogic, C. H.
Papadimitriou and M. Sideri, "Incremental recompilation of knowledge", J. Artificial
Intelligence Res. 8 (1998), 23-37, doi:10.1613/jair.380, Theorem 1. -/
public theorem hornCore_npComplete :
    Cslib.Complexity.NPComplete hornCoreDec :=
  Cslib.Complexity.NPComplete.mk hornCore_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_hornCore)

end MetaMathlibExt.Complexity.NPComplete.HornCore
