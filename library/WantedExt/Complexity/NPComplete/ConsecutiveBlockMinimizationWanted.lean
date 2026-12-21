/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.ConsecutiveBlockMinimizationDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

/-!
# NP-hardness of CONSECUTIVE BLOCK MINIMIZATION

The decision problem uses the matrix and block ends defined in
`CSLibExt.Complexity.NPComplete.ConsecutiveBlockMinimizationDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization

/-- **SAT reduces to CONSECUTIVE BLOCK MINIMIZATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR17]; Kou (1977). -/
public theorem_wanted satDec_polyManyOneRed_consecutiveBlockMinimization :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consecutiveBlockMinimizationDec

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization
