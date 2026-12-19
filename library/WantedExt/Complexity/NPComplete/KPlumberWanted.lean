/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.KPlumberDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

/-!
# NP-hardness of KPLUMBER
-/

namespace MetaMathlibExt.Complexity.NPComplete.KPlumber

/-- **SAT reduces to KPLUMBER.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Král', Majerech, Sgall, Tichý and Woeginger (2004). -/
public theorem_wanted satDec_polyManyOneRed_kPlumber :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kPlumberDec

end MetaMathlibExt.Complexity.NPComplete.KPlumber
