/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAKARO is NP-complete

Source:
C. Iwamoto, M. Haruishi and T. Ibusuki, "Computational complexity of Herugolf and Makaro",
IEICE Transactions on Fundamentals of Electronics, Communications and Computer Sciences
E102-A(9) (2019), 1118-1125, doi:10.1587/transfun.E102.A.1118; conference version:
"Herugolf and Makaro are NP-complete", 9th International Conference on Fun with Algorithms
(FUN 2018), LIPIcs 100 (2018), 24:1-24:11, doi:10.4230/LIPIcs.FUN.2018.24.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MakaroDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Makaro

/-- **SAT reduces to MAKARO.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Iwamoto, Haruishi and Ibusuki (2019). -/
public theorem_wanted satDec_polyManyOneRed_makaro :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec makaroDec

end MetaMathlibExt.Complexity.NPComplete.Makaro
