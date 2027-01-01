/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeneralizedInstantInsanityDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GeneralizedInstantInsanitySatDecPolyManyOneRedGeneralizedInstantInsanity
import CSLibExt.Complexity.NPComplete.GeneralizedInstantInsanityMemNP

/-!
# GENERALIZED INSTANT INSANITY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedInstantInsanity

/-- **GENERALIZED INSTANT INSANITY is NP-complete.** The decision problem GENERALIZED INSTANT
INSANITY on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Sources:
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GP15] GENERALIZED INSTANT INSANITY.
- E. Robertson and I. Munro, "NP-completeness, puzzles and games", Utilitas Mathematica 13 (1978),
  99-116. -/
public theorem generalizedInstantInsanity_npComplete :
    Cslib.Complexity.NPComplete generalizedInstantInsanityDec :=
  Cslib.Complexity.NPComplete.mk generalizedInstantInsanity_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_generalizedInstantInsanity)

end MetaMathlibExt.Complexity.NPComplete.GeneralizedInstantInsanity
