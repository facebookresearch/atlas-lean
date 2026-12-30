/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedRuralPostmanDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DirectedRuralPostmanHardness
import CSLibExt.Complexity.NPComplete.DirectedRuralPostmanMemNP

/-!
# DIRECTED RURAL POSTMAN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedRuralPostman

/-- **DIRECTED RURAL POSTMAN is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND27] RURAL POSTMAN, comment on p. 213.
J. K. Lenstra and A. H. G. Rinnooy Kan, "On general routing problems", Networks 6 (1976),
273-280, doi:10.1002/net.3230060305, Theorem (p. 275). -/
public theorem directedRuralPostman_npComplete :
    Cslib.Complexity.NPComplete directedRuralPostmanDec :=
  Cslib.Complexity.NPComplete.mk directedRuralPostman_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_directedRuralPostman)

end MetaMathlibExt.Complexity.NPComplete.DirectedRuralPostman
