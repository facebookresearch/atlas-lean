/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.CryptarithmDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Cryptarithm

/-- **SAT reduces to CRYPTARITHM.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Eppstein (1987). -/
public theorem_wanted satDec_polyManyOneRed_cryptarithm :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cryptarithmDec

end MetaMathlibExt.Complexity.NPComplete.Cryptarithm
