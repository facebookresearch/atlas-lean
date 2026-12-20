/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# POLARITY OF (2K₂, C₅)-FREE GRAPHS is NP-complete

Source:
V. B. Le and R. Nevries, "Complexity and algorithms for recognizing polar and monopolar
graphs", Theoretical Computer Science 528 (2014), 1-11, doi:10.1016/j.tcs.2014.01.032
(recognizing polar graphs is NP-complete on `{2K₂, C₅}`-free co-planar graphs).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeDefs
public import CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree

/-!
# POLARITY OF (2K₂, C₅)-FREE GRAPHS is NP-complete

`PolarityTwoKTwoCFiveFreeDefs` defines the decision problem and `PolarityTwoKTwoCFiveFreeMemNP`
proves membership in NP. The remaining half of NP-completeness is the reduction from SAT.
-/

/-- **SAT reduces to POLARITY OF (2K₂, C₅)-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Le and Nevries (2014). -/
public theorem_wanted satDec_polyManyOneRed_polarityTwoKTwoCFiveFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec polarityTwoKTwoCFiveFreeDec

end MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree
