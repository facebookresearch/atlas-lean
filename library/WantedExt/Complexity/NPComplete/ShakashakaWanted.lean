/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SHAKASHAKA is NP-complete

Source:
E. D. Demaine, Y. Okamoto, R. Uehara and Y. Uno, "Computational complexity and an integer
programming model of Shakashaka", IEICE Transactions on Fundamentals of Electronics,
Communications and Computer Sciences E97-A(6) (2014), 1213-1219,
doi:10.1587/transfun.E97.A.1213 (conference version: 25th Canadian Conference on
Computational Geometry, CCCG 2013), Section 2 (definition) and Theorem 1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ShakashakaDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Shakashaka

/-- **SAT reduces to SHAKASHAKA.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Demaine, Okamoto, Uehara and Uno (2014), Theorem 1. -/
public theorem_wanted satDec_polyManyOneRed_shakashaka :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shakashakaDec

end MetaMathlibExt.Complexity.NPComplete.Shakashaka
