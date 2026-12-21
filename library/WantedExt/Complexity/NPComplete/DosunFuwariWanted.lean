/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.DosunFuwariDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

namespace MetaMathlibExt.Complexity.NPComplete.DosunFuwari

/-- **SAT reduces to DOSUN-FUWARI.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Iwamoto and Ibusuki (2018). -/
public theorem_wanted satDec_polyManyOneRed_dosunFuwari :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dosunFuwariDec

end MetaMathlibExt.Complexity.NPComplete.DosunFuwari
