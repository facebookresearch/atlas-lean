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
public import CSLibExt.Complexity.NPComplete.CliqueWidthDefs

/-!
# NP-hardness of CLIQUE-WIDTH

`CSLibExt.Complexity.NPComplete.CliqueWidthMemNP` proves membership in NP.
The remaining statement asks for a polynomial-time reduction from SAT.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueWidth

/-- **SAT reduces to CLIQUE-WIDTH.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Fellows, Rosamond, Rotics and Szeider (2009). -/
public theorem_wanted satDec_polyManyOneRed_cliqueWidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueWidthDec

end MetaMathlibExt.Complexity.NPComplete.CliqueWidth
