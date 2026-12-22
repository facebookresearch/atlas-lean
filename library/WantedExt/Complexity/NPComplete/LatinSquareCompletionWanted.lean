/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LATIN SQUARE COMPLETION is NP-complete

Source:
C. J. Colbourn, "The complexity of completing partial Latin squares" (1984).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.LatinSquareCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion

/-- **SAT reduces to LATIN SQUARE COMPLETION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: C. J. Colbourn, "The complexity of completing partial Latin
squares" (1984). -/
public theorem_wanted satDec_polyManyOneRed_latinSquareCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec latinSquareCompletionDec

end MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion
