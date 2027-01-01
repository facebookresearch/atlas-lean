/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesMemNP
import CSLibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesSatDecPolyManyOneRedStrongInequivalenceForMonadicRecursionSchemes
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemes

/-- **STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES is NP-complete.** The decision problem on
bitstrings, for two linear monadic recursion schemes, belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [PO17] STRONG INEQUIVALENCE FOR MONADIC RECURSION
SCHEMES, p. 277 (reference [Constable, Hunt, and Sahni, 1974]; transformation from STRONG
INEQUIVALENCE OF IANOV SCHEMES). H. B. Hunt III, R. L. Constable and S. Sahni, "On the computational
complexity of program scheme equivalence", SIAM Journal on Computing 9 (1980), 396-416,
doi:10.1137/0209031 (journal version of the 1974 Cornell report GJ cites: strong equivalence of
linear monadic recursion schemes is NP-complete). -/
public theorem strongInequivalenceForMonadicRecursionSchemes_npComplete :
    Cslib.Complexity.NPComplete strongInequivalenceForMonadicRecursionSchemesDec :=
  Cslib.Complexity.NPComplete.mk strongInequivalenceForMonadicRecursionSchemes_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_strongInequivalenceForMonadicRecursionSchemes)

end MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemes
