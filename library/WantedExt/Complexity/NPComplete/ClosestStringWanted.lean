/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CLOSEST STRING is NP-complete

Source:
J. K. Lanctot et al., "Distinguishing string selection problems" (2003); M. Frances and A.
Litman, "On covering problems of codes" (1997).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.ClosestStringMemNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

/-!
# SAT reduces to CLOSEST STRING

`ClosestStringMemNP` defines the binary CLOSEST STRING decision problem and proves its
membership in `Cslib.Complexity.NP`. This module states the remaining polynomial-time
many-one reduction from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to CLOSEST STRING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: J. K. Lanctot et al., "Distinguishing string selection
problems" (2003); M. Frances and A. Litman, "On covering problems of codes" (1997). -/
public theorem_wanted satDec_polyManyOneRed_closestString :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec closestStringDec

end MetaMathlibExt.Complexity.NPComplete.ClosestString
