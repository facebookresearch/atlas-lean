/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NONOGRAM is NP-complete

Source:
N. Ueda and T. Nagao, "NP-completeness results for nonogram via parsimonious reductions"
(1996).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.NonogramDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Nonogram

/-!
# NONOGRAM is NP-complete

The membership theorem is proved separately. The remaining target is a polynomial-time
many-one reduction from SAT.
-/

/-- **SAT reduces to NONOGRAM.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: N. Ueda and T. Nagao, "NP-completeness results for nonogram
via parsimonious reductions" (1996). -/
public theorem_wanted satDec_polyManyOneRed_nonogram :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nonogramDec

end MetaMathlibExt.Complexity.NPComplete.Nonogram
