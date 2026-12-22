/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.ShuffleSquare
public import CSLibExt.Computability.CookLevin

/-!
# NP-hardness of UNSHUFFLING A SQUARE

Source:
S. Buss and M. Soltys, "Unshuffling a square is NP-hard", Journal of Computer and System
Sciences 80(4) (2014), 766-776, doi:10.1016/j.jcss.2013.11.002, arXiv:1211.7161
(Section 1, definition of shuffle and square; Theorem 3).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShuffleSquare

/-- **SAT reduces to UNSHUFFLING A SQUARE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Buss and Soltys (2014), Theorem 3. -/
public theorem_wanted satDec_polyManyOneRed_shuffleSquare :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shuffleSquareDec

end MetaMathlibExt.Complexity.NPComplete.ShuffleSquare
