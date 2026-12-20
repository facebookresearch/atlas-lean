/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BranchwidthMemNP

namespace MetaMathlibExt.Complexity.NPComplete.Branchwidth

/-- **SAT reduces to BRANCHWIDTH.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Seymour and Thomas (1994). -/
public theorem_wanted satDec_polyManyOneRed_branchwidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec branchwidthDec

end MetaMathlibExt.Complexity.NPComplete.Branchwidth
