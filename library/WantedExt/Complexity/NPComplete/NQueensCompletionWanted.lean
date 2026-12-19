/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.NQueensCompletionMemNP
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NQueensCompletion

/-- **SAT reduces to N-QUEENS COMPLETION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Gent, Jefferson and Nightingale (2017), Theorem 37. -/
public theorem_wanted satDec_polyManyOneRed_nQueensCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nQueensCompletionDec

end MetaMathlibExt.Complexity.NPComplete.NQueensCompletion
