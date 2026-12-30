/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BipartiteContractionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BipartiteContraction
import CSLibExt.Complexity.NPComplete.BipartiteContractionMemNP

/-!
# BIPARTITE CONTRACTION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteContraction

/-- **BIPARTITE CONTRACTION is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: P. Heggernes, P. van 't Hof, D. Lokshtanov and C. Paul, "Obtaining a bipartite graph by
contracting few edges", SIAM Journal on Discrete Mathematics 27(4) (2013), 2143-2156,
doi:10.1137/130907392 (arXiv:1102.5441), Sections 1, 2 and 5. -/
public theorem bipartiteContraction_npComplete :
    Cslib.Complexity.NPComplete bipartiteContractionDec :=
  Cslib.Complexity.NPComplete.mk bipartiteContraction_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_bipartiteContraction)

end MetaMathlibExt.Complexity.NPComplete.BipartiteContraction
