/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletionHardness
import CSLibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # ANOTHER COMPLETION OF A PARTIAL LATIN SQUARE is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion

/-- **ANOTHER COMPLETION OF A PARTIAL LATIN SQUARE is NP-complete.** The decision problem over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983),
397-411, doi:10.1016/0196-6774(83)90019-6, problem [2] PARTIAL LATIN SQUARE EXTENDABILITY,
comment.

Source: C. J. Colbourn, M. J. Colbourn and D. R. Stinson, "The computational complexity of
recognizing critical sets", Graph Theory Singapore 1983, Lecture Notes in Mathematics 1073
(1984), 248-253, doi:10.1007/BFb0073124. -/
public theorem partialLatinSquareAnotherCompletion_npComplete :
    Cslib.Complexity.NPComplete partialLatinSquareAnotherCompletionDec :=
  Cslib.Complexity.NPComplete.mk partialLatinSquareAnotherCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partialLatinSquareAnotherCompletion)

end MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion
